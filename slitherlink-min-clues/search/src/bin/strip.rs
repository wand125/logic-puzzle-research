// 帯の計算: 幅 WD の帯に収まるループの内側 S を、上から 1 行ずつ決めていく。
// 数行より上は完全に決まるので、そこでの「局所の別解」は確実に正しい。
// 別解をつぶすヒントの置き方も行ごとに持ち回り、必要なヒント数が K を超えた枝を切る。
// 最後まで残った形（局所の下界が K 以下の形）を出力する。
//
// 使い方: strip <WD> <K> [最大マス数（0 で無制限）] [スレッド数]
// 内部の座標: 行 0 は空（最上段の 1 つ上）、列 0 と列 W-1 は空（帯の外側 1 列）。S は列 1..=WD。
use std::sync::atomic::{AtomicU64, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};

const RING: [(i32, i32); 8] = [(-1, 0), (-1, 1), (0, 1), (1, 1), (1, 0), (1, -1), (0, -1), (-1, -1)];
const N4: [(i32, i32); 4] = [(-1, 0), (0, 1), (1, 0), (0, -1)];
type C = (i32, i32);

struct St {
    w: i32,
    k: u8,
    amax: u32,
    rows: Vec<u32>,
    nodes: u64,
    found: Vec<(u8, Vec<u32>)>,
    maxrows: usize,
    exact: bool,
    hmax: i32,
    wcache: std::collections::HashMap<u32, std::rc::Rc<Vec<u16>>>,
    dead: std::collections::HashSet<Vec<u128>>,
    hits: u64,
}

impl St {
    #[inline]
    fn at(&self, y: i32, x: i32) -> bool {
        y >= 0 && (y as usize) < self.rows.len() && x >= 0 && x < self.w && (self.rows[y as usize] >> x) & 1 == 1
    }
    fn cnt(&self, y: i32, x: i32) -> u8 {
        let a = self.at(y, x);
        N4.iter().filter(|&&(dy, dx)| self.at(y + dy, x + dx) != a).count() as u8
    }
    fn flip(&mut self, p: C) {
        self.rows[p.0 as usize] ^= 1 << p.1;
    }
    fn ok_cell(&self, p: C) -> bool {
        p.0 >= 0 && (p.0 as usize) < self.rows.len() && p.1 >= 0 && p.1 < self.w
    }
    // 輪（8 近傍）での「内」の連なりと「外」の連なりの数。どれかが上下左右を含まなければ ok=false
    fn ring_runs(&self, y: i32, x: i32) -> (u32, u32, bool) {
        let mut v = [false; 8];
        for (i, &(dy, dx)) in RING.iter().enumerate() {
            v[i] = self.at(y + dy, x + dx);
        }
        if v.iter().all(|&a| a == v[0]) {
            return if v[0] { (1, 0, true) } else { (0, 1, true) };
        }
        let mut s = 0;
        while v[s] == v[(s + 7) % 8] {
            s += 1;
        }
        let (mut nin, mut nout, mut ok) = (0, 0, true);
        let mut i = 0;
        while i < 8 {
            let a = v[(s + i) % 8];
            let mut has4 = false;
            let mut j = i;
            while j < 8 && v[(s + j) % 8] == a {
                if (s + j) % 2 == 0 {
                    has4 = true;
                }
                j += 1;
            }
            if a {
                nin += 1
            } else {
                nout += 1
            }
            if !has4 {
                ok = false;
            }
            i = j;
        }
        (nin, nout, ok)
    }
    fn simple(&self, p: C) -> bool {
        self.ring_runs(p.0, p.1) == (1, 1, true)
    }
    fn straight(&self, p: C) -> bool {
        self.ring_runs(p.0, p.1) == (2, 2, true)
    }
    fn checker_near(&self, y: i32, x: i32) -> bool {
        for by in y - 1..=y {
            for bx in x - 1..=x {
                let (a, b, c, d) = (self.at(by, bx), self.at(by, bx + 1), self.at(by + 1, bx), self.at(by + 1, bx + 1));
                if a == d && b == c && a != b {
                    return true;
                }
            }
        }
        false
    }
    // from と同じ状態のマスを、u から 3 マス以内（決まっている行だけ）でたどった集合
    fn flood(&self, from: C, u: C) -> Vec<C> {
        let a = self.at(from.0, from.1);
        let top = self.rows.len() as i32 - 1;
        let mut seen: Vec<C> = vec![from];
        let mut i = 0;
        while i < seen.len() {
            let p = seen[i];
            i += 1;
            for (dy, dx) in N4 {
                let q = (p.0 + dy, p.1 + dx);
                if (q.0 - u.0).abs() <= 3 && (q.1 - u.1).abs() <= 3 && q.0 <= top && q.0 >= -1 && q.1 >= -1 && q.1 <= self.w && self.at(q.0, q.1) == a && !seen.contains(&q) {
                    seen.push(q);
                }
            }
        }
        seen
    }
    fn before(&self, f: &[C]) -> Vec<(C, u8)> {
        let mut v: Vec<(C, u8)> = vec![];
        for &(y, x) in f {
            for (dy, dx) in [(0, 0), (-1, 0), (0, 1), (1, 0), (0, -1)] {
                let c = (y + dy, x + dx);
                if !v.iter().any(|e| e.0 == c) {
                    v.push((c, self.cnt(c.0, c.1)));
                }
            }
        }
        v
    }
    // f を反転したとき数字が変わる「ヒントを置けるマス」を、行 base からのビット集合で返す
    fn blocking(&mut self, f: &[C], base: i32) -> u128 {
        let b = self.before(f);
        for &p in f {
            self.flip(p);
        }
        let mut r = 0u128;
        for &(c, n) in &b {
            if (n == 1 || n == 2) && self.cnt(c.0, c.1) != n {
                debug_assert!(c.0 >= base && c.0 < base + 5 && c.1 >= 0 && c.1 < self.w);
                r |= 1u128 << ((c.0 - base) * self.w + c.1);
            }
        }
        for &p in f {
            self.flip(p);
        }
        r
    }
    // 行 y を足した直後に確定する別解（反転するマスのうち最も下が行 y-2 のもの）を集める。
    // つぶせない別解があれば None
    fn moves(&mut self, y: i32) -> Option<Vec<u128>> {
        let t = y - 2;
        let base = y - 5;
        let mut sets: Vec<u128> = vec![];
        if t < 0 {
            return Some(sets);
        }
        macro_rules! push {
            ($s:expr) => {{
                let s: u128 = $s;
                if s == 0 {
                    return None;
                }
                if !sets.contains(&s) {
                    sets.push(s);
                }
            }};
        }
        // 3×3 の窓（行 t-2..t、最下行を必ず含む）の中のマスを、1 マスずつ「形を保つ反転」の順で反転できる組み合わせ全部。
        // 1 マス反転と近い 2 マス反転もここに含まれる。結果は窓のまわり 7×7 の模様だけで決まるので覚えておく。
        for x in -2..self.w {
            // 7 行ぶんの模様（列 x-2..x+4）
            let mut p = [0u32; 7];
            for dy in 0..7 {
                let ry = t - 4 + dy;
                if ry >= 0 && (ry as usize) < self.rows.len() {
                    let r = self.rows[ry as usize];
                    p[dy as usize] = if x >= 2 { r >> (x - 2) } else { r << (2 - x) } & 0x7f;
                }
            }
            // 反転の可否と数字の変化は、中央 5×5 の模様だけで決まる
            let mut key = 0u64;
            for dy in 0..5 {
                key |= ((p[dy + 1] >> 1 & 31) as u64) << (dy * 5);
            }
            for i in 0..3 {
                if x + i >= 0 && x + i < self.w {
                    key |= 1 << (25 + i);
                }
                if t - 2 + i >= 0 {
                    key |= 1 << (28 + i);
                }
            }
            if key >> 25 & 7 == 0 {
                continue;
            }
            // ヒントを置けるマス（数字が 1 か 2）は 7×7 から求める
            let mut clu = 0u32;
            for dy in 1..6 {
                let (a, b, c, d) = (p[dy] ^ p[dy - 1], p[dy] ^ p[dy + 1], p[dy] ^ (p[dy] << 1), p[dy] ^ (p[dy] >> 1));
                let ones = a ^ b ^ c ^ d;
                let twos = (a & b) ^ (c & d) ^ ((a ^ b) & (c ^ d));
                clu |= ((ones ^ twos) >> 1 & 31) << ((dy - 1) * 5);
            }
            let entry = WC.with(|c| {
                let mut c = c.borrow_mut();
                c.entry(key).or_insert_with(|| std::rc::Rc::new(window_sets(key))).clone()
            });
            for &cs in entry.iter() {
                let m = cs & clu;
                if m == 0 {
                    return None;
                }
                let mut s = 0u128;
                for ly in 0..5 {
                    let chunk = (m >> (5 * ly) & 31) as u128;
                    s |= if x >= 1 { chunk << (x - 1) } else { chunk >> (1 - x) } << (ly * self.w);
                }
                push!(s);
            }
        }
        if t >= 1 && std::env::var("NO_INT").is_err() {
            // 行 t の連続した 3〜10 マスを、端から順に反転
            for x in 0..self.w {
                for dir in [1i32, -1] {
                    let mut f: Vec<C> = vec![];
                    for len in 1..=10 {
                        let c = (t, x + dir * (len - 1));
                        if !self.ok_cell(c) || !self.simple(c) {
                            break;
                        }
                        self.flip(c);
                        f.push(c);
                        if len >= 4 {
                            for &p in &f {
                                self.flip(p);
                            }
                            let b = self.blocking(&f, base);
                            for &p in &f {
                                self.flip(p);
                            }
                            if b == 0 {
                                for &p in &f {
                                    self.flip(p);
                                }
                                return None;
                            }
                            if !sets.contains(&b) {
                                sets.push(b);
                            }
                        }
                    }
                    for &p in &f {
                        self.flip(p);
                    }
                }
            }
        }
        // 通路を切って別の所でつなぎ直す（内と外を入れ替えた形も同じ理屈）
        let no_t2 = std::env::var("NO_T2").is_ok();
        for uy in t - 2..=t {
            if no_t2 {
                break;
            }
            for ux in 0..self.w {
                let u = (uy, ux);
                if uy < 0 || !self.straight(u) {
                    continue;
                }
                let a = self.at(uy, ux);
                let ps: Vec<C> = N4.iter().map(|&(dy, dx)| (uy + dy, ux + dx)).filter(|&p| self.at(p.0, p.1) == a).collect();
                if ps.len() != 2 {
                    continue;
                }
                self.flip(u);
                let f1 = self.flood(ps[0], u);
                let f2 = self.flood(ps[1], u);
                if f1.contains(&ps[1]) {
                    self.flip(u);
                    continue;
                }
                // つなぎ直しの候補 g と、その両隣がどちら側か（1, 2, 不明 0）
                let mut cand: Vec<(C, [C; 2], [u8; 2])> = vec![];
                for gy in uy - 2..=(uy + 2).min(t) {
                    for gx in ux - 2..=ux + 2 {
                        let g = (gy, gx);
                        if !self.ok_cell(g) || g == u || self.at(gy, gx) == a || !self.straight(g) {
                            continue;
                        }
                        let qs: Vec<C> = N4.iter().map(|&(dy, dx)| (gy + dy, gx + dx)).filter(|&p| self.at(p.0, p.1) == a).collect();
                        if qs.len() != 2 {
                            continue;
                        }
                        self.flip(g);
                        let bad = self.checker_near(uy, ux) || self.checker_near(gy, gx);
                        self.flip(g);
                        if bad {
                            continue;
                        }
                        let cls = |q: C| if f1.contains(&q) { 1 } else if f2.contains(&q) { 2 } else { 0 };
                        cand.push((g, [qs[0], qs[1]], [cls(qs[0]), cls(qs[1])]));
                    }
                }
                self.flip(u);
                let mut res: Vec<Vec<C>> = vec![];
                for (i, c1) in cand.iter().enumerate() {
                    let top1 = u.0.max(c1.0 .0);
                    if (c1.2 == [1, 2] || c1.2 == [2, 1]) && top1 == t {
                        res.push(vec![u, c1.0]);
                    }
                    // どちらか一方は必ず正しい、という 2 つの候補
                    for c2 in cand.iter().skip(i + 1) {
                        if top1.max(c2.0 .0) != t {
                            continue;
                        }
                        for (i1, i2) in [(0, 0), (0, 1), (1, 0), (1, 1)] {
                            // c1 は i1 側が 1（または 2）で反対が不明、c2 は i2 側が逆で反対が不明、不明どうしがつながっている
                            let (k1, o1) = (c1.2[i1], c1.2[1 - i1]);
                            let (k2, o2) = (c2.2[i2], c2.2[1 - i2]);
                            if o1 == 0 && o2 == 0 && k1 != 0 && k2 != 0 && k1 != k2 {
                                self.flip(u);
                                let f = self.flood(c1.1[1 - i1], u);
                                self.flip(u);
                                if f.contains(&c2.1[1 - i2]) {
                                    res.push(vec![u, c1.0, u, c2.0]);
                                }
                            }
                        }
                    }
                }
                for r in res {
                    let mut s = self.blocking(&r[0..2], base);
                    if r.len() == 4 {
                        s |= self.blocking(&r[2..4], base);
                    }
                    push!(s);
                }
            }
        }
        Some(sets)
    }
    // 次に足す行を y とする。反転するマスのうち最も下が行 y-2 の別解について、「数字が変わるマスの集合」を集める。
    // 行 y-1 までで決まる。ヒントを置けるマスかどうか（行 y に左右される）は子ごとに後で掛ける。
    fn pre(&mut self) -> Vec<u128> {
        let y = self.rows.len() as i32;
        let t = y - 2;
        let base = y - 5;
        let mut sets: Vec<u128> = vec![];
        if t < 0 {
            return sets;
        }
        macro_rules! push {
            ($s:expr) => {{
                let s: u128 = $s;
                if !sets.contains(&s) {
                    sets.push(s);
                }
            }};
        }
        // 3×3 の窓（行 t-2..t、最下行を必ず含む）の中のマスを、1 マスずつ「形を保つ反転」の順で反転できる組み合わせ全部。
        // 1 マス反転と近い 2 マス反転もここに含まれる。結果は窓のまわり 7×7 の模様だけで決まるので覚えておく。
        for x in -2..self.w {
            // 7 行ぶんの模様（列 x-2..x+4）
            let mut p = [0u32; 7];
            for dy in 0..7 {
                let ry = t - 4 + dy;
                if ry >= 0 && (ry as usize) < self.rows.len() {
                    let r = self.rows[ry as usize];
                    p[dy as usize] = if x >= 2 { r >> (x - 2) } else { r << (2 - x) } & 0x7f;
                }
            }
            // 反転の可否と数字の変化は、中央 5×5 の模様だけで決まる
            let mut key = 0u64;
            for dy in 0..5 {
                key |= ((p[dy + 1] >> 1 & 31) as u64) << (dy * 5);
            }
            for i in 0..3 {
                if x + i >= 0 && x + i < self.w {
                    key |= 1 << (25 + i);
                }
                if t - 2 + i >= 0 {
                    key |= 1 << (28 + i);
                }
            }
            if key >> 25 & 7 == 0 {
                continue;
            }
            let entry = WC.with(|c| {
                let mut c = c.borrow_mut();
                c.entry(key).or_insert_with(|| std::rc::Rc::new(window_sets(key))).clone()
            });
            for &cs in entry.iter() {
                let m = cs;
                let mut s = 0u128;
                for ly in 0..5 {
                    let chunk = (m >> (5 * ly) & 31) as u128;
                    s |= if x >= 1 { chunk << (x - 1) } else { chunk >> (1 - x) } << (ly * self.w);
                }
                push!(s);
            }
        }
        // 通路を切って別の所でつなぎ直す（内と外を入れ替えた形も同じ理屈）
        let no_t2 = std::env::var("NO_T2").is_ok();
        for uy in t - 2..=t {
            if no_t2 {
                break;
            }
            for ux in 0..self.w {
                let u = (uy, ux);
                if uy < 0 || !self.straight(u) {
                    continue;
                }
                let a = self.at(uy, ux);
                let ps: Vec<C> = N4.iter().map(|&(dy, dx)| (uy + dy, ux + dx)).filter(|&p| self.at(p.0, p.1) == a).collect();
                if ps.len() != 2 {
                    continue;
                }
                self.flip(u);
                let f1 = self.flood(ps[0], u);
                let f2 = self.flood(ps[1], u);
                if f1.contains(&ps[1]) {
                    self.flip(u);
                    continue;
                }
                // つなぎ直しの候補 g と、その両隣がどちら側か（1, 2, 不明 0）
                let mut cand: Vec<(C, [C; 2], [u8; 2])> = vec![];
                for gy in uy - 2..=(uy + 2).min(t) {
                    for gx in ux - 2..=ux + 2 {
                        let g = (gy, gx);
                        if !self.ok_cell(g) || g == u || self.at(gy, gx) == a || !self.straight(g) {
                            continue;
                        }
                        let qs: Vec<C> = N4.iter().map(|&(dy, dx)| (gy + dy, gx + dx)).filter(|&p| self.at(p.0, p.1) == a).collect();
                        if qs.len() != 2 {
                            continue;
                        }
                        self.flip(g);
                        let bad = self.checker_near(uy, ux) || self.checker_near(gy, gx);
                        self.flip(g);
                        if bad {
                            continue;
                        }
                        let cls = |q: C| if f1.contains(&q) { 1 } else if f2.contains(&q) { 2 } else { 0 };
                        cand.push((g, [qs[0], qs[1]], [cls(qs[0]), cls(qs[1])]));
                    }
                }
                self.flip(u);
                let mut res: Vec<Vec<C>> = vec![];
                for (i, c1) in cand.iter().enumerate() {
                    let top1 = u.0.max(c1.0 .0);
                    if (c1.2 == [1, 2] || c1.2 == [2, 1]) && top1 == t {
                        res.push(vec![u, c1.0]);
                    }
                    // どちらか一方は必ず正しい、という 2 つの候補
                    for c2 in cand.iter().skip(i + 1) {
                        if top1.max(c2.0 .0) != t {
                            continue;
                        }
                        for (i1, i2) in [(0, 0), (0, 1), (1, 0), (1, 1)] {
                            // c1 は i1 側が 1（または 2）で反対が不明、c2 は i2 側が逆で反対が不明、不明どうしがつながっている
                            let (k1, o1) = (c1.2[i1], c1.2[1 - i1]);
                            let (k2, o2) = (c2.2[i2], c2.2[1 - i2]);
                            if o1 == 0 && o2 == 0 && k1 != 0 && k2 != 0 && k1 != k2 {
                                self.flip(u);
                                let f = self.flood(c1.1[1 - i1], u);
                                self.flip(u);
                                if f.contains(&c2.1[1 - i2]) {
                                    res.push(vec![u, c1.0, u, c2.0]);
                                }
                            }
                        }
                    }
                }
                for r in res {
                    // 反転するマスが行 base+1 より上にあると、数字が変わるマスが表の範囲（行 base から 5 行）の外に出る。
                    // 外のマスに置いたヒントを数えられないので、そのような別解は使わない（枝刈りが弱くなるだけで、正しさは保たれる）
                    if r.iter().any(|c| c.0 - 1 < base) {
                        continue;
                    }
                    let mut s = self.changed(&r[0..2], base);
                    if r.len() == 4 {
                        s |= self.changed(&r[2..4], base);
                    }
                    push!(s);
                }
            }
        }
        sets
    }
    // f を反転したとき数字が変わるマス全部（ヒントを置けるかは問わない）を、行 base からのビット集合で返す
    fn changed(&mut self, f: &[C], base: i32) -> u128 {
        let b = self.before(f);
        for &p in f {
            self.flip(p);
        }
        let mut r = 0u128;
        for &(c, n) in &b {
            if c.1 >= 0 && c.1 < self.w && c.0 >= base && c.0 < base + 5 && self.cnt(c.0, c.1) != n {
                r |= 1u128 << ((c.0 - base) * self.w + c.1);
            }
        }
        for &p in f {
            self.flip(p);
        }
        r
    }
    // 行 r のうち数字が 1 か 2 のマス（上・自分・下の行から）
    fn clu_row(above: u32, cur: u32, below: u32, w: i32) -> u32 {
        let (a, b, c, d) = (cur ^ above, cur ^ below, cur ^ (cur << 1), cur ^ (cur >> 1));
        let ones = a ^ b ^ c ^ d;
        let twos = (a & b) ^ (c & d) ^ ((a ^ b) & (c ^ d));
        (ones ^ twos) & ((1u32 << w) - 1)
    }
    // 行 r のうち数字がちょうど 1 のマス
    fn one_row(above: u32, cur: u32, below: u32, w: i32) -> u32 {
        let (a, b, c, d) = (cur ^ above, cur ^ below, cur ^ (cur << 1), cur ^ (cur >> 1));
        let ones = a ^ b ^ c ^ d;
        let twos = (a & b) ^ (c & d) ^ ((a ^ b) & (c ^ d));
        (ones & !twos) & ((1u32 << w) - 1)
    }
    fn one_fixed(&self) -> u128 {
        let y = self.rows.len() as i32;
        let g = |r: i32| if r >= 0 && r < y { self.rows[r as usize] } else { 0 };
        let mut m = 0u128;
        for i in 0..4 {
            let r = y - 5 + i;
            m |= (St::one_row(g(r - 1), g(r), g(r + 1), self.w) as u128) << (i * self.w);
        }
        m
    }
    // 1 のヒントの数の上限。定理 2(w+h)+8+(1 の数) ≤ 4n から。h は今の高さ（幅以上と分かっている）
    fn one_limit(&self, h: i32) -> u8 {
        if !self.exact {
            return 255;
        }
        let wd = self.w - 2;
        let v = 4 * self.k as i32 - 8 - 2 * (wd + h.max(wd));
        if v < 0 { 0 } else { v.min(255) as u8 }
    }
    // 行 y-5..y-2 のヒントを置けるマス（行 y-1 の分は子ごとに足す）
    fn clu_fixed(&self) -> u128 {
        let y = self.rows.len() as i32;
        let g = |r: i32| if r >= 0 && r < y { self.rows[r as usize] } else { 0 };
        let mut m = 0u128;
        for i in 0..4 {
            let r = y - 5 + i;
            m |= (St::clu_row(g(r - 1), g(r), g(r + 1), self.w) as u128) << (i * self.w);
        }
        m
    }
}

#[derive(Default)]
struct Fx(u64);
impl std::hash::Hasher for Fx {
    fn finish(&self) -> u64 {
        self.0
    }
    fn write(&mut self, _: &[u8]) {
        unreachable!()
    }
    fn write_u64(&mut self, v: u64) {
        let h = v.wrapping_mul(0x9E3779B97F4A7C15);
        self.0 = h ^ (h >> 29);
    }
}
static T_MOVES: AtomicU64 = AtomicU64::new(0);
static T_ADV: AtomicU64 = AtomicU64::new(0);
static N_TAB: AtomicU64 = AtomicU64::new(0);
static N_SETS: AtomicU64 = AtomicU64::new(0);
static N_CHILD: AtomicU64 = AtomicU64::new(0);
thread_local! {
    static WC: std::cell::RefCell<std::collections::HashMap<u64, std::rc::Rc<Vec<u32>>, std::hash::BuildHasherDefault<Fx>>> = Default::default();
}

// 5×5 の模様（中央 3×3 が窓）について、窓の最下行を含み、1 マスずつ「形を保つ反転」の順に反転できる
// 組み合わせごとに、数字が変わるマスの集合（5×5 の 25 ビット）を返す。極小のものだけ残す。
// 5×5 の外は見ない（輪の判定は窓のマスの 8 近傍、数字の変化は反転したマスとその隣だけで決まる）
fn window_sets(key: u64) -> Vec<u32> {
    let mut g = [false; 25];
    for i in 0..25 {
        g[i] = key >> i & 1 == 1;
    }
    let okcell = |b: usize| key >> (25 + b % 3) & 1 == 1 && key >> (28 + b / 3) & 1 == 1;
    fn simple(g: &[bool; 25], y: usize, x: usize) -> bool {
        let mut v = [false; 8];
        for (i, &(dy, dx)) in RING.iter().enumerate() {
            v[i] = g[((y as i32 + dy) * 5 + x as i32 + dx) as usize];
        }
        if v.iter().all(|&a| a == v[0]) {
            return false;
        }
        let mut s = 0;
        while v[s] == v[(s + 7) % 8] {
            s += 1;
        }
        let (mut runs, mut i) = (0, 0);
        while i < 8 {
            let a = v[(s + i) % 8];
            let mut has4 = false;
            let mut j = i;
            while j < 8 && v[(s + j) % 8] == a {
                if (s + j) % 2 == 0 {
                    has4 = true;
                }
                j += 1;
            }
            if !has4 {
                return false;
            }
            runs += 1;
            i = j;
        }
        runs == 2
    }
    let mut reach = vec![false; 512];
    reach[0] = true;
    let mut order: Vec<usize> = (0..512).collect();
    order.sort_by_key(|m| m.count_ones());
    let mut out: Vec<u32> = vec![];
    for &m in &order {
        if !reach[m] {
            continue;
        }
        let mut h = g;
        for b in 0..9 {
            if m >> b & 1 == 1 {
                let i = (1 + b / 3) * 5 + 1 + b % 3;
                h[i] = !h[i];
            }
        }
        if m != 0 && m >> 6 != 0 {
            // マス q の数字の変化: 上下左右それぞれについて「違う側か」が変わったかを数える
            let mut s = 0u32;
            for q in 0..25usize {
                let (qy, qx) = ((q / 5) as i32, (q % 5) as i32);
                let mut d = 0i32;
                for (dy, dx) in N4 {
                    let (ny, nx) = (qy + dy, qx + dx);
                    if ny < 0 || ny >= 5 || nx < 0 || nx >= 5 {
                        continue; // 5×5 の外は反転しないし、q が窓の外なら q 自身も変わらない
                    }
                    let n = (ny * 5 + nx) as usize;
                    d += (h[q] != h[n]) as i32 - (g[q] != g[n]) as i32;
                }
                // q が窓のマス（反転しうる）なら 4 近傍は全部 5×5 の中にある。窓の外のマスは自分が変わらないので、
                // 5×5 の外の隣との関係は変わらない。
                if d != 0 {
                    s |= 1 << q;
                }
            }
            out.push(s);
        }
        for b in 0..9 {
            if m >> b & 1 == 0 && okcell(b) && simple(&h, 1 + b / 3, 1 + b % 3) {
                reach[m | 1 << b] = true;
            }
        }
    }
    out.sort_by_key(|s| s.count_ones());
    let mut min: Vec<u32> = vec![];
    for s in out {
        if !min.iter().any(|&t| t & s == t) {
            min.push(s);
        }
    }
    min
}

// 5×5 の模様（中央 3×3 が窓）について、窓の最下行を含み、3 マス以上で、
// 1 マスずつ「形を保つ反転」の順に反転できる組み合わせ（9 ビット）を全部返す
fn window_moves(pat: u32) -> Vec<u16> {
    fn simple(g: &[bool; 25], y: usize, x: usize) -> bool {
        let mut v = [false; 8];
        for (i, &(dy, dx)) in RING.iter().enumerate() {
            v[i] = g[((y as i32 + dy) * 5 + x as i32 + dx) as usize];
        }
        if v.iter().all(|&a| a == v[0]) {
            return false;
        }
        let mut s = 0;
        while v[s] == v[(s + 7) % 8] {
            s += 1;
        }
        let (mut runs, mut i) = (0, 0);
        while i < 8 {
            let a = v[(s + i) % 8];
            let mut has4 = false;
            let mut j = i;
            while j < 8 && v[(s + j) % 8] == a {
                if (s + j) % 2 == 0 {
                    has4 = true;
                }
                j += 1;
            }
            if !has4 {
                return false;
            }
            runs += 1;
            i = j;
        }
        runs == 2
    }
    let mut g = [false; 25];
    for i in 0..25 {
        g[i] = pat >> i & 1 == 1;
    }
    // reach[m] = 組み合わせ m に、順に反転してたどり着ける
    let mut reach = vec![false; 512];
    reach[0] = true;
    let mut order: Vec<usize> = (0..512).collect();
    order.sort_by_key(|m| m.count_ones());
    for &m in &order {
        if !reach[m] {
            continue;
        }
        let mut h = g;
        for b in 0..9 {
            if m >> b & 1 == 1 {
                let i = (1 + b / 3) * 5 + 1 + b % 3;
                h[i] = !h[i];
            }
        }
        for b in 0..9 {
            if m >> b & 1 == 0 && simple(&h, 1 + b / 3, 1 + b % 3) {
                reach[m | 1 << b] = true;
            }
        }
    }
    (1..512usize).filter(|&m| reach[m] && m.count_ones() >= 3 && m >> 6 != 0).map(|m| m as u16).collect()
}

// ヒントの置き方の表（直近 5 行ぶんの配置 → 最小の個数）を 1 行進める
// ones は置いたヒントのうち「1」の数。one はいまの窓で数字が 1 のマス、lim は 1 のヒントの上限
fn advance(table: &[(u128, u8, u8)], sets: &[u128], w: i32, k: u8, one: u128, lim: u8) -> Vec<(u128, u8, u8)> {
    let mut out: Vec<(u128, u8, u8)> = vec![];
    fn rec(cfg: u128, cost: u8, ones: u8, sets: &[u128], k: u8, one: u128, lim: u8, out: &mut Vec<(u128, u8, u8)>) {
        match sets.iter().find(|&&s| s & cfg == 0) {
            None => {
                // 支配される置き方は捨てる
                if out.iter().any(|&(c, n, o)| c & cfg == cfg && n <= cost && o <= ones) {
                    return;
                }
                out.retain(|&(c, n, o)| !(cfg & c == c && cost <= n && ones <= o));
                out.push((cfg, cost, ones));
            }
            Some(&s) => {
                if cost >= k {
                    return;
                }
                let mut r = s;
                while r != 0 {
                    let e = r & r.wrapping_neg();
                    r ^= e;
                    let o = ones + (one & e != 0) as u8;
                    if o > lim {
                        continue;
                    }
                    rec(cfg | e, cost + 1, o, sets, k, one, lim, out);
                }
            }
        }
    }
    for &(cfg, cost, ones) in table {
        if ones <= lim {
            rec(cfg >> w, cost, ones, sets, k, one, lim, &mut out);
        }
    }
    out
}

// 行のつながりラベルを更新。None = つながらない部分ができた。Some((ラベル, 完成したか))
fn relabel(prev_row: u32, prev_lab: &[u8], row: u32, w: i32) -> Option<(Vec<u8>, bool)> {
    let w = w as usize;
    let mut parent: Vec<u8> = (0..(2 * w + 2) as u8).collect();
    fn find(p: &mut Vec<u8>, mut a: u8) -> u8 {
        while p[a as usize] != a {
            a = p[a as usize];
        }
        a
    }
    let mut lab = vec![0u8; w];
    let mut next = (w + 1) as u8;
    let mut x = 0;
    while x < w {
        if (row >> x) & 1 == 0 {
            x += 1;
            continue;
        }
        let id = next;
        next += 1;
        while x < w && (row >> x) & 1 == 1 {
            lab[x] = id;
            if (prev_row >> x) & 1 == 1 {
                let (a, b) = (find(&mut parent, id), find(&mut parent, prev_lab[x]));
                if a != b {
                    parent[a as usize] = b;
                }
            }
            x += 1;
        }
    }
    // 下に続かない古いかたまりがあれば、それが全体でない限り失敗
    let mut old: Vec<u8> = vec![];
    for x in 0..w {
        if (prev_row >> x) & 1 == 1 {
            let r = find(&mut parent, prev_lab[x]);
            if !old.contains(&r) {
                old.push(r);
            }
        }
    }
    let mut cont: Vec<u8> = vec![];
    for x in 0..w {
        if lab[x] != 0 {
            let r = find(&mut parent, lab[x]);
            if !cont.contains(&r) {
                cont.push(r);
            }
        }
    }
    if row == 0 {
        return if old.len() == 1 { Some((lab, true)) } else { None };
    }
    if old.iter().any(|r| !cont.contains(r)) {
        return None;
    }
    // ラベルを 1..=w に詰め直す
    let mut map: Vec<(u8, u8)> = vec![];
    for x in 0..w {
        if lab[x] != 0 {
            let r = find(&mut parent, lab[x]);
            let n = match map.iter().find(|m| m.0 == r) {
                Some(m) => m.1,
                None => {
                    let n = map.len() as u8 + 1;
                    map.push((r, n));
                    n
                }
            };
            lab[x] = n;
        }
    }
    Some((lab, false))
}

fn valid_shape(rows: &[u32], w: i32) -> bool {
    // 穴がないこと（外側が 1 つにつながっている）
    let h = rows.len() as i32;
    let at = |y: i32, x: i32| y >= 0 && y < h && x >= 0 && x < w && (rows[y as usize] >> x) & 1 == 1;
    let mut seen = vec![false; ((h + 2) * (w + 2)) as usize];
    let idx = |y: i32, x: i32| ((y + 1) * (w + 2) + x + 1) as usize;
    let mut st = vec![(-1, -1)];
    seen[idx(-1, -1)] = true;
    let mut n = 1;
    while let Some((y, x)) = st.pop() {
        for (dy, dx) in N4 {
            let (yy, xx) = (y + dy, x + dx);
            if yy >= -1 && yy <= h && xx >= -1 && xx <= w && !at(yy, xx) && !seen[idx(yy, xx)] {
                seen[idx(yy, xx)] = true;
                n += 1;
                st.push((yy, xx));
            }
        }
    }
    let cells: u32 = rows.iter().map(|r| r.count_ones()).sum();
    n + cells as i32 == (h + 2) * (w + 2)
}

type Table = Vec<(u128, u8, u8)>;

// 子の行 row を足したときの集合（数字が変わるマス ∩ ヒントを置けるマス）。つぶせない別解があれば None
fn child_sets(pre: &[u128], clu: u128) -> Option<Vec<u128>> {
    let mut sets: Vec<u128> = Vec::with_capacity(pre.len());
    for &c in pre {
        let m = c & clu;
        if m == 0 {
            return None;
        }
        if !sets.contains(&m) {
            sets.push(m);
        }
    }
    Some(sets)
}

fn dfs(s: &mut St, lab: &[u8], table: &[(u128, u8, u8)], area: u32, only: &[u32]) {
    s.nodes += 1;
    let touch: u32 = s.rows.iter().fold(0, |a, &r| a | r);
    let y = s.rows.len() as i32;
    let prev = *s.rows.last().unwrap();
    let prev2 = if y >= 2 { s.rows[y as usize - 2] } else { 0 };
    let wd = s.w - 2;
    // 行 y-1 までで決まるものを先に作る
    let t1 = std::time::Instant::now();
    let pre = s.pre();
    let clu_fixed = s.clu_fixed();
    let one_fixed = s.one_fixed();
    T_MOVES.fetch_add(t1.elapsed().as_nanos() as u64, Ordering::Relaxed);
    // 子ごとに変わるのは、行 y-1 のどのマスにヒントを置けるかだけ。同じなら結果も同じなので覚えておく
    let mut memo: std::collections::HashMap<u64, Option<std::rc::Rc<Table>>, std::hash::BuildHasherDefault<Fx>> = Default::default();
    for m in 0..(1u32 << wd) {
        let row = m << 1;
        if let Some(&o) = only.first() {
            if row != o {
                continue;
            }
        }
        // 高さの上限（別に証明した定理から）。達していたら、ここで終わる形だけ
        if s.hmax > 0 && y - 1 >= s.hmax && row != 0 {
            continue;
        }
        if y == 1 && row == 0 {
            continue;
        }
        if s.amax > 0 && area + row.count_ones() > s.amax {
            continue;
        }
        // 斜めだけで接する形は不可
        let (a, b) = (prev, row);
        let diag = ((a & !b) & ((!a & b) >> 1)) | ((!a & b) & ((a & !b) >> 1));
        if diag & ((1 << (s.w - 1)) - 1) != 0 {
            continue;
        }
        let clu_last = St::clu_row(prev2, prev, row, s.w);
        let one_last = St::one_row(prev2, prev, row, s.w);
        let one_mask = one_fixed | (one_last as u128) << (4 * s.w);
        if row == 0 {
            // 対象は「幅ちょうど WD・高さ WD 以上」の形だけ。外れるものは数えずに飛ばす
            if s.exact && !(touch >> (s.w - 2) & 1 == 1 && touch >> 1 & 1 == 1 && s.rows.len() as i32 - 1 >= s.w - 2) {
                continue;
            }
            let Some((_, done)) = relabel(prev, lab, row, s.w) else { continue };
            assert!(done);
            // 完成。空行を足して残りの別解を数える
            let len0 = s.rows.len();
            let mut tb = table.to_vec();
            let mut ok = true;
            let mut pre_i = pre.clone();
            for i in 0..3 {
                let (clu, onem) = if i == 0 {
                    (clu_fixed | (clu_last as u128) << (4 * s.w), one_mask)
                } else {
                    let n = s.rows.len();
                    (s.clu_fixed() | (St::clu_row(s.rows[n - 2], s.rows[n - 1], 0, s.w) as u128) << (4 * s.w),
                     s.one_fixed() | (St::one_row(s.rows[n - 2], s.rows[n - 1], 0, s.w) as u128) << (4 * s.w))
                };
                let lim = s.one_limit(len0 as i32 - 1);
                match child_sets(&pre_i, clu) {
                    None => {
                        ok = false;
                        break;
                    }
                    Some(sets) => {
                        tb = advance(&tb, &sets, s.w, s.k, onem, lim);
                        if tb.is_empty() {
                            ok = false;
                            break;
                        }
                    }
                }
                s.rows.push(0);
                if i < 2 {
                    pre_i = s.pre();
                }
            }
            s.rows.truncate(len0);
            let exact_ok = !s.exact || (touch >> (s.w - 2) & 1 == 1 && s.rows.len() as i32 - 1 >= s.w - 2);
            if ok && exact_ok && valid_shape(&s.rows, s.w) && s.rows.iter().any(|r| r & 2 != 0) {
                let c = tb.iter().map(|e| e.1).min().unwrap();
                s.found.push((c, s.rows.clone()));
            }
            continue;
        }
        // まだ数えていない先のヒント: 最下段のふくらみ止めに 1 個。
        // 左端の列・右端の列にまだ届いていなければ、それぞれの端のふくらみ止めも先の行に要る
        let t2n = touch | row;
        let need = if s.exact { ((t2n >> 1 & 1 == 0) as u8 + (t2n >> (s.w - 2) & 1 == 0) as u8).max(1) } else { 1 };
        if need >= s.k {
            continue;
        }
        N_CHILD.fetch_add(1, Ordering::Relaxed);
        let mkey = (clu_last as u64) << 32 | (one_last as u64) << 8 | need as u64;
        let tb = match memo.get(&mkey) {
            Some(e) => e.clone(),
            None => {
                let t2 = std::time::Instant::now();
                let r = child_sets(&pre, clu_fixed | (clu_last as u128) << (4 * s.w)).and_then(|sets| {
                    let tb = advance(table, &sets, s.w, s.k - need, one_mask, s.one_limit(y));
                    if tb.is_empty() {
                        None
                    } else {
                        Some(std::rc::Rc::new(tb))
                    }
                });
                T_ADV.fetch_add(t2.elapsed().as_nanos() as u64, Ordering::Relaxed);
                N_TAB.fetch_add(table.len() as u64, Ordering::Relaxed);
                N_SETS.fetch_add(1, Ordering::Relaxed);
                memo.insert(mkey, r.clone());
                r
            }
        };
        let Some(tb) = tb else { continue };
        let Some((nlab, _)) = relabel(prev, lab, row, s.w) else { continue };
        s.rows.push(row);
        if s.rows.len() > s.maxrows {
            s.maxrows = s.rows.len();
        }
        dfs(s, &nlab, &tb, area + row.count_ones(), if only.is_empty() { only } else { &only[1..] });
        s.rows.pop();
    }
}

fn main() {
    let a: Vec<String> = std::env::args().collect();
    let wd: i32 = a[1].parse().unwrap();
    let k: u8 = a[2].parse().unwrap();
    let amax: u32 = a.get(3).map_or(0, |s| s.parse().unwrap());
    let th: usize = a.get(4).map_or(1, |s| s.parse().unwrap());
    let exact: bool = a.get(5).map_or(true, |s| s != "0");
    let hmax: i32 = a.get(6).map_or(0, |s| s.parse().unwrap());
    let w = wd + 2;
    assert!(5 * w <= 120 && w <= 16);
    let t0 = std::time::Instant::now();
    // 最初の 2 行で仕事を分ける
    let mut firsts: Vec<(u32, u32)> = vec![];
    for r1 in 1..(1u32 << wd) {
        // 左右を裏返した形は同じ問題なので、最初の行が裏返しより大きいものは省く
        let rev = (0..wd).fold(0u32, |acc, i| acc | ((r1 >> i & 1) << (wd - 1 - i)));
        if exact && rev < r1 {
            continue;
        }
        for r2 in 0..(1u32 << wd) {
            firsts.push((r1 << 1, r2 << 1));
        }
    }
    let firsts = Arc::new(firsts);
    // 途中経過の記録（引数 7）。仕事 1 つが終わるたびに、残った形と「TASK 番号」を追記する。
    // 同じ引数でもう一度起動すると、記録済みの仕事を飛ばして続きから始める（中断と再開）。
    let state_path: Option<String> = a.get(7).cloned();
    // SPLIT=e: 終わっていない仕事を、さらに先の e 行で細かく分けて並列に回す（重い仕事が少数だけ残ったとき用）。
    // 記録は「SUB 仕事番号 e 小分け番号 手数」。仕事の小分けが全部終わったら「TASK 仕事番号 0」も書く。
    let split: usize = std::env::var("SPLIT").ok().map_or(0, |v| v.parse().unwrap());
    let subs_of = |r2: u32| -> Vec<Vec<u32>> {
        // 途中で空行（形の終わり）が来たら、その先は分けない
        let mut cur: Vec<Vec<u32>> = vec![vec![]];
        let mut open: Vec<bool> = vec![r2 != 0];
        for _ in 0..split {
            let (mut nc, mut no) = (vec![], vec![]);
            for (pfx, &op) in cur.iter().zip(open.iter()) {
                if !op {
                    nc.push(pfx.clone());
                    no.push(false);
                    continue;
                }
                for m in 0..(1u32 << wd) {
                    let mut q = pfx.clone();
                    q.push(m << 1);
                    nc.push(q);
                    no.push(m != 0);
                }
            }
            cur = nc;
            open = no;
        }
        cur
    };
    let mut done_set = vec![false; firsts.len()];
    let mut sub_done: std::collections::HashSet<(usize, usize)> = Default::default();
    let mut loaded: Vec<(u8, Vec<u32>)> = vec![];
    let mut loaded_nodes = 0u64;
    let header = format!("HEADER wd {} k {} amax {} exact {} hmax {} tasks {}", wd, k, amax, exact, hmax, firsts.len());
    if let Some(p) = &state_path {
        if let Ok(text) = std::fs::read_to_string(p) {
            // 1 回目: 終わった仕事を集める
            for l in text.lines() {
                let t: Vec<&str> = l.split_whitespace().collect();
                if t.len() == 3 && t[0] == "TASK" {
                    done_set[t[1].parse::<usize>().unwrap()] = true;
                }
            }
            let mut pending: Vec<(u8, Vec<u32>)> = vec![];
            for (ln, l) in text.lines().enumerate() {
                let t: Vec<&str> = l.split_whitespace().collect();
                if ln == 0 {
                    assert_eq!(l, header, "state file was made with different arguments");
                } else if t.len() == 3 && t[0] == "SHAPE" {
                    let mut rows = vec![0u32];
                    rows.extend(t[2].split(',').map(|r| u32::from_str_radix(r, 16).unwrap() << 1));
                    pending.push((t[1].parse().unwrap(), rows));
                } else if t.len() == 3 && t[0] == "TASK" {
                    // TASK 行まで書けている仕事だけを採用する（途中で切れた行は捨てる）
                    loaded_nodes += t[2].parse::<u64>().unwrap();
                    loaded.append(&mut pending);
                } else if t.len() == 5 && t[0] == "SUB" {
                    let (i, e, j): (usize, usize, usize) = (t[1].parse().unwrap(), t[2].parse().unwrap(), t[3].parse().unwrap());
                    // 分け方が今と同じ小分けか、仕事ごと終わっているものだけ採用する
                    if done_set[i] || e == split {
                        if !done_set[i] {
                            sub_done.insert((i, j));
                        }
                        loaded_nodes += t[4].parse::<u64>().unwrap();
                        loaded.append(&mut pending);
                    } else {
                        pending.clear();
                    }
                }
            }
        } else {
            std::fs::write(p, format!("{}\n", header)).unwrap();
        }
    }
    let ndone0 = done_set.iter().filter(|&&d| d).count();
    // 仕事の一覧（仕事番号, 小分け番号, 先の行）
    let mut jobs: Vec<(usize, usize, Vec<u32>)> = vec![];
    let mut remain: Vec<AtomicUsize> = (0..firsts.len()).map(|_| AtomicUsize::new(0)).collect();
    let mut nsub_total = 0usize;
    for i in 0..firsts.len() {
        if done_set[i] {
            continue;
        }
        for (j, pfx) in subs_of(firsts[i].1).into_iter().enumerate() {
            nsub_total += 1;
            if !sub_done.contains(&(i, j)) {
                *remain[i].get_mut() += 1;
                jobs.push((i, j, pfx));
            }
        }
    }
    let nsub_done0 = nsub_total - jobs.len();
    if state_path.is_some() {
        eprintln!("resume: {} of {} tasks already done, {} shapes loaded; split {} subtasks {} of {} done", ndone0, firsts.len(), loaded.len(), split, nsub_done0, nsub_total);
    }
    let jobs = Arc::new(jobs);
    let remain = Arc::new(remain);
    let state_file = Arc::new(Mutex::new(state_path.as_ref().map(|p| std::fs::OpenOptions::new().append(true).open(p).unwrap())));
    let ndone = Arc::new(AtomicUsize::new(ndone0));
    let nsub = Arc::new(AtomicUsize::new(nsub_done0));
    let last_report = Arc::new(Mutex::new(std::time::Instant::now()));
    let next = Arc::new(AtomicUsize::new(0));
    let nodes = Arc::new(AtomicU64::new(loaded_nodes));
    let out: Arc<Mutex<(Vec<(u8, Vec<u32>)>, usize)>> = Arc::new(Mutex::new((loaded, 0)));
    let mut hs = vec![];
    for _ in 0..th.max(1) {
        let (firsts, next, nodes, out) = (firsts.clone(), next.clone(), nodes.clone(), out.clone());
        let (jobs, remain, nsub, state_file, ndone, last_report) = (jobs.clone(), remain.clone(), nsub.clone(), state_file.clone(), ndone.clone(), last_report.clone());
        hs.push(std::thread::Builder::new().stack_size(512 << 20).spawn(move || loop {
            let ji = next.fetch_add(1, Ordering::Relaxed);
            if ji >= jobs.len() {
                break;
            }
            let (i, j, ref pfx) = jobs[ji];
            let (row, row2) = firsts[i];
            let mut only = vec![row, row2];
            only.extend(pfx.iter().copied());
            let mut s = St { w, k, amax, rows: vec![0], nodes: 0, found: vec![], maxrows: 0, exact, hmax, wcache: Default::default(), dead: Default::default(), hits: 0 };
            if !(amax > 0 && row.count_ones() > amax) {
                let lab0 = vec![0u8; w as usize];
                dfs(&mut s, &lab0, &[(0, 0, 0)], 0, &only);
            }
            nodes.fetch_add(s.nodes, Ordering::Relaxed);
            let task_done;
            {
                use std::io::Write;
                let mut f = state_file.lock().unwrap();
                task_done = remain[i].fetch_sub(1, Ordering::Relaxed) == 1;
                if let Some(f) = f.as_mut() {
                    let mut buf = String::new();
                    for (c, rows) in &s.found {
                        buf += &format!("SHAPE {} {}\n", c, rows[1..].iter().map(|r| format!("{:x}", r >> 1)).collect::<Vec<_>>().join(","));
                    }
                    if split == 0 {
                        buf += &format!("TASK {} {}\n", i, s.nodes);
                    } else {
                        buf += &format!("SUB {} {} {} {}\n", i, split, j, s.nodes);
                        if task_done {
                            buf += &format!("TASK {} 0\n", i);
                        }
                    }
                    f.write_all(buf.as_bytes()).unwrap();
                    f.flush().unwrap();
                }
            }
            let d = if task_done { ndone.fetch_add(1, Ordering::Relaxed) + 1 } else { ndone.load(Ordering::Relaxed) };
            let sd = nsub.fetch_add(1, Ordering::Relaxed) + 1;
            let mut o = out.lock().unwrap();
            o.0.append(&mut s.found);
            o.1 = o.1.max(s.maxrows);
            let mut lr = last_report.lock().unwrap();
            if lr.elapsed().as_secs() >= 60 {
                *lr = std::time::Instant::now();
                eprintln!("progress: tasks {}/{} ({:.1}%) shapes {} nodes {} elapsed {:.0}s subs {}/{}", d, firsts.len(), 100.0 * d as f64 / firsts.len() as f64, o.0.len(), nodes.load(Ordering::Relaxed), t0.elapsed().as_secs_f64(), sd, nsub_total);
            }
        }).unwrap());
    }
    for h in hs {
        h.join().unwrap();
    }
    let o = out.lock().unwrap();
    for (c, rows) in &o.0 {
        println!("SHAPE {} {}", c, rows[1..].iter().map(|r| format!("{:x}", r >> 1)).collect::<Vec<_>>().join(","));
    }
    let mut hist = vec![0usize; k as usize + 1];
    for (c, _) in &o.0 {
        hist[*c as usize] += 1;
    }
    eprintln!("advance calls {} avg input table {:.1} pre-sets avg ?", N_SETS.load(Ordering::Relaxed), N_TAB.load(Ordering::Relaxed) as f64 / N_SETS.load(Ordering::Relaxed).max(1) as f64);
    eprintln!("prof: children {} moves {:.1}s advance {:.1}s ", N_CHILD.load(Ordering::Relaxed), T_MOVES.load(Ordering::Relaxed) as f64 / 1e9, T_ADV.load(Ordering::Relaxed) as f64 / 1e9);
    println!("DONE WD {} K {} shapes {} hist {:?} nodes {} maxrows {} t={:.1}s", wd, k, o.0.len(), hist, nodes.load(Ordering::Relaxed), o.1, t0.elapsed().as_secs_f64());
}
