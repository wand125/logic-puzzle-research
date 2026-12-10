// 領域 S（ループの内側）を面積順に全部作り、1 と 2 のヒントだけで S を唯一解にする最小ヒント数を求める。
// 使い方: minsearch <最大面積> <上限ヒント数 B> <余白 M> <スレッド数> [最小面積]
use cspuz_rs_puzzles::puzzles::slitherlink::enumerate_answers_slitherlink;
use std::collections::HashSet;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};

type P = Vec<(i8, i8)>;
const N4: [(i32, i32); 4] = [(1, 0), (-1, 0), (0, 1), (0, -1)];

fn norm(mut c: P) -> P {
    let my = c.iter().map(|p| p.0).min().unwrap();
    let mx = c.iter().map(|p| p.1).min().unwrap();
    for p in c.iter_mut() {
        p.0 -= my;
        p.1 -= mx;
    }
    c.sort();
    c
}
fn canon(c: &P) -> P {
    let mut best: Option<P> = None;
    let mut cur = c.clone();
    for _ in 0..2 {
        for _ in 0..4 {
            cur = cur.iter().map(|&(y, x)| (x, -y)).collect();
            let n = norm(cur.clone());
            if best.as_ref().map_or(true, |b| n < *b) {
                best = Some(n);
            }
        }
        cur = cur.iter().map(|&(y, x)| (y, -x)).collect();
    }
    best.unwrap()
}

struct G {
    h: usize,
    w: usize,
    v: Vec<bool>,
}
impl G {
    fn at(&self, y: i32, x: i32) -> bool {
        y >= 0 && x >= 0 && (y as usize) < self.h && (x as usize) < self.w && self.v[y as usize * self.w + x as usize]
    }
    fn cnt(&self, y: i32, x: i32) -> u8 {
        let a = self.at(y, x);
        N4.iter().filter(|&&(dy, dx)| self.at(y + dy, x + dx) != a).count() as u8
    }
    // 8 近傍の輪で「内」の連なりと「外」の連なりがちょうど 1 つずつ（どちらも上下左右を含む）なら、反転しても輪は 1 本のまま
    fn simple(&self, y: i32, x: i32) -> bool {
        const R: [(i32, i32); 8] = [(-1, 0), (-1, 1), (0, 1), (1, 1), (1, 0), (1, -1), (0, -1), (-1, -1)];
        let mut v = [false; 8];
        for (i, &(dy, dx)) in R.iter().enumerate() {
            v[i] = self.at(y + dy, x + dx);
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
    // cells を 1 マスずつ、どの時点でも「形を保つ反転」になる順番で反転できるか（self は反転前）
    fn sequential(&mut self, cells: &[usize]) -> bool {
        let n = cells.len();
        let mut dead = vec![false; 1 << n];
        fn rec(g: &mut G, cells: &[usize], done: usize, dead: &mut Vec<bool>) -> bool {
            if done + 1 == 1 << cells.len() {
                return true;
            }
            if dead[done] {
                return false;
            }
            for (i, &c) in cells.iter().enumerate() {
                if done >> i & 1 == 0 && g.simple((c / g.w) as i32, (c % g.w) as i32) {
                    g.v[c] = !g.v[c];
                    let r = rec(g, cells, done | 1 << i, dead);
                    g.v[c] = !g.v[c];
                    if r {
                        return true;
                    }
                }
            }
            dead[done] = true;
            false
        }
        rec(self, cells, 0, &mut dead)
    }
    // 内側が連結・穴なし・斜めだけの接触なし（境界が 1 本の輪）
    fn valid(&self) -> bool {
        let (h, w) = (self.h as i32, self.w as i32);
        let total = self.v.iter().filter(|&&b| b).count();
        if total == 0 {
            return false;
        }
        for y in 0..h - 1 {
            for x in 0..w - 1 {
                let (a, b, c, d) = (self.at(y, x), self.at(y, x + 1), self.at(y + 1, x), self.at(y + 1, x + 1));
                if a == d && b == c && a != b {
                    return false;
                }
            }
        }
        // 内側の連結
        let start = self.v.iter().position(|&b| b).unwrap();
        let mut seen = vec![false; self.v.len()];
        let mut st = vec![start];
        seen[start] = true;
        let mut n = 1;
        while let Some(i) = st.pop() {
            let (y, x) = ((i / self.w) as i32, (i % self.w) as i32);
            for (dy, dx) in N4 {
                let (yy, xx) = (y + dy, x + dx);
                if self.at(yy, xx) {
                    let j = yy as usize * self.w + xx as usize;
                    if !seen[j] {
                        seen[j] = true;
                        n += 1;
                        st.push(j);
                    }
                }
            }
        }
        if n != total {
            return false;
        }
        // 外側の連結（窓の外は 1 つにつながっている）
        let mut seen = vec![false; self.v.len()];
        let mut st = vec![];
        let mut m = 0;
        for y in 0..h {
            for x in 0..w {
                if (y == 0 || x == 0 || y == h - 1 || x == w - 1) && !self.at(y, x) {
                    let j = y as usize * self.w + x as usize;
                    seen[j] = true;
                    m += 1;
                    st.push(j);
                }
            }
        }
        while let Some(i) = st.pop() {
            let (y, x) = ((i / self.w) as i32, (i % self.w) as i32);
            for (dy, dx) in N4 {
                let (yy, xx) = (y + dy, x + dx);
                if yy >= 0 && xx >= 0 && yy < h && xx < w && !self.at(yy, xx) {
                    let j = yy as usize * self.w + xx as usize;
                    if !seen[j] {
                        seen[j] = true;
                        m += 1;
                        st.push(j);
                    }
                }
            }
        }
        m + total == self.v.len()
    }
}

fn hit(sets: &[u128], chosen: u128, mut excl: u128, k: u32) -> Option<u128> {
    let mut best: Option<u128> = None;
    let mut un: Vec<u128> = Vec::new();
    for &s in sets {
        if s & chosen == 0 {
            let t = s & !excl;
            if t == 0 {
                return None;
            }
            un.push(t);
            if best.map_or(true, |b| t.count_ones() < b.count_ones()) {
                best = Some(t);
            }
        }
    }
    let Some(b) = best else { return Some(chosen) };
    if k == 0 {
        return None;
    }
    // 互いに素な未ヒット集合の数が下界
    un.sort_by_key(|t| t.count_ones());
    let mut used = 0u128;
    let mut lb = 0;
    for &t in &un {
        if t & used == 0 {
            used |= t;
            lb += 1;
            if lb > k {
                return None;
            }
        }
    }
    let mut r = b;
    while r != 0 {
        let e = r & r.wrapping_neg();
        r ^= e;
        if let Some(a) = hit(sets, chosen | e, excl, k - 1) {
            return Some(a);
        }
        excl |= e;
    }
    None
}

struct Res {
    k: u32,
    text: String,
}

// 戻り値: None = 全ヒントでも唯一でない。Some(k) = 最小ヒント数（B を超えたら B+1）
fn local_bound(p: &P, bound: u32, m: usize) -> Option<Res> {
    let off = (m + 1) as i32;
    let h = (p.iter().map(|c| c.0).max().unwrap() as i32 + 2 * off + 1) as usize;
    let w = (p.iter().map(|c| c.1).max().unwrap() as i32 + 2 * off + 1) as usize;
    let mut g = G { h, w, v: vec![false; h * w] };
    for &(y, x) in p {
        g.v[(y as i32 + off) as usize * w + (x as i32 + off) as usize] = true;
    }
    let mut cells: Vec<(usize, u8)> = Vec::new();
    for i in 0..h * w {
        let c = g.cnt((i / w) as i32, (i % w) as i32);
        if c == 1 || c == 2 {
            cells.push((i, c));
        }
    }
    assert!(cells.len() <= 128, "ヒントを置けるマスが 128 個を超えた（u128 に入らない）");
    let diff = |t: &G| -> u128 {
        let mut d = 0u128;
        for (j, &(i, c)) in cells.iter().enumerate() {
            if t.cnt((i / w) as i32, (i % w) as i32) != c {
                d |= 1 << j;
            }
        }
        d
    };
    let mut sets: Vec<u128> = Vec::new();
    let mut seen: HashSet<u128> = HashSet::new();
    for i in 0..h * w {
        let mut t = G { h, w, v: g.v.clone() };
        t.v[i] = !t.v[i];
        if t.valid() {
            let d = diff(&t);
            if d == 0 {
                return None;
            }
            if seen.insert(d) {
                sets.push(d);
            }
        }
        for j in i + 1..h * w {
            let (dy, dx) = ((j / w) as i32 - (i / w) as i32, (j % w) as i32 - (i % w) as i32);
            if dy.abs() > 2 || dx.abs() > 2 {
                continue;
            }
            let mut t2 = G { h, w, v: t.v.clone() };
            t2.v[j] = !t2.v[j];
            if t2.valid() {
                let d = diff(&t2);
                if d == 0 {
                    return None;
                }
                if seen.insert(d) {
                    sets.push(d);
                }
            }
        }
    }
    let mode: u32 = std::env::var("LOCALMODE").ok().map_or(0, |s| s.parse().unwrap());
    if mode & 2 != 0 {
        // 3×3 の窓の中のマスを好きな組み合わせで反転
        for y in 0..h.saturating_sub(2) {
            for x in 0..w.saturating_sub(2) {
                for mask in 1u32..512 {
                    if mask.count_ones() < 3 {
                        continue;
                    }
                    let mut t = G { h, w, v: g.v.clone() };
                    let mut cs: Vec<usize> = vec![];
                    for b in 0..9 {
                        if mask >> b & 1 == 1 {
                            let i = (y + b / 3) * w + x + b % 3;
                            t.v[i] = !t.v[i];
                            cs.push(i);
                        }
                    }
                    let okv = if mode & 8 != 0 { let mut g2 = G { h, w, v: g.v.clone() }; g2.sequential(&cs) } else { t.valid() };
                    if okv {
                        let d = diff(&t);
                        if d == 0 {
                            return None;
                        }
                        if seen.insert(d) {
                            sets.push(d);
                        }
                    }
                }
            }
        }
    }
    if mode & 4 != 0 {
        // 1 行または 1 列の、連続した 3〜10 マスをまとめて反転
        for i in 0..h * w {
            for (dy, dx) in [(0usize, 1usize), (1, 0)] {
                let mut t = G { h, w, v: g.v.clone() };
                let mut cs: Vec<usize> = vec![];
                for len in 1..=10 {
                    let (y, x) = (i / w + dy * (len - 1), i % w + dx * (len - 1));
                    if y >= h || x >= w {
                        break;
                    }
                    t.v[y * w + x] = !t.v[y * w + x];
                    cs.push(y * w + x);
                    let okv = len >= 3 && if mode & 8 != 0 { let mut g2 = G { h, w, v: g.v.clone() }; g2.sequential(&cs) } else { t.valid() };
                    if okv {
                        let d = diff(&t);
                        if d == 0 {
                            return None;
                        }
                        if seen.insert(d) {
                            sets.push(d);
                        }
                    }
                }
            }
        }
    }
    let mut perim = 0u32;
    for i in 0..h * w {
        if g.v[i] {
            perim += g.cnt((i / w) as i32, (i % w) as i32) as u32;
        }
    }
    let mut k = 1;
    while k <= bound {
        if hit(&sets, 0, 0, k).is_some() {
            return Some(Res { k, text: perim.to_string() });
        }
        k += 1;
    }
    Some(Res { k: bound + 1, text: perim.to_string() })
}

fn minclue(p: &P, bound: u32, m: usize) -> Option<Res> {
    let off = (m + 1) as i32;
    let h = (p.iter().map(|c| c.0).max().unwrap() as i32 + 2 * off + 1) as usize;
    let w = (p.iter().map(|c| c.1).max().unwrap() as i32 + 2 * off + 1) as usize;
    let mut g = G { h, w, v: vec![false; h * w] };
    for &(y, x) in p {
        g.v[(y as i32 + off) as usize * w + (x as i32 + off) as usize] = true;
    }
    let mut cells: Vec<(usize, u8)> = Vec::new();
    for i in 0..h * w {
        let c = g.cnt((i / w) as i32, (i % w) as i32);
        if c == 1 || c == 2 {
            cells.push((i, c));
        }
    }
    assert!(cells.len() <= 128, "ヒントを置けるマスが 128 個を超えた（u128 に入らない）");
    let board = |mask: u128| -> Vec<Vec<Option<i32>>> {
        let mut b = vec![vec![None; w]; h];
        for (j, &(i, c)) in cells.iter().enumerate() {
            if mask >> j & 1 == 1 {
                b[i / w][i % w] = Some(c as i32);
            }
        }
        b
    };
    let fullmask: u128 = if cells.len() == 128 { !0 } else { (1u128 << cells.len()) - 1 };
    if enumerate_answers_slitherlink(false, &board(fullmask), 2).len() != 1 {
        return None;
    }
    let diff = |t: &G| -> u128 {
        let mut d = 0u128;
        for (j, &(i, c)) in cells.iter().enumerate() {
            if t.cnt((i / w) as i32, (i % w) as i32) != c {
                d |= 1 << j;
            }
        }
        d
    };
    let mut sets: Vec<u128> = Vec::new();
    let mut seen: HashSet<u128> = HashSet::new();
    for i in 0..h * w {
        let mut t = G { h, w, v: g.v.clone() };
        t.v[i] = !t.v[i];
        if t.valid() {
            let d = diff(&t);
            if seen.insert(d) {
                sets.push(d);
            }
        }
    }
    let mut k = 1;
    while k <= bound {
        let Some(hs) = hit(&sets, 0, 0, k) else {
            k += 1;
            continue;
        };
        let ans = enumerate_answers_slitherlink(false, &board(hs), 12);
        let mut found = false;
        for a in &ans {
            let mut t = G { h, w, v: vec![false; h * w] };
            for y in 0..h {
                let mut inside = false;
                for x in 0..w {
                    if a.vertical[y][x] {
                        inside = !inside;
                    }
                    t.v[y * w + x] = inside;
                }
            }
            if t.v != g.v {
                found = true;
                let d = diff(&t);
                assert!(d != 0);
                if seen.insert(d) {
                    sets.push(d);
                }
            }
        }
        if !found {
            let mut s = String::new();
            for y in 0..h {
                for x in 0..w {
                    let i = y * w + x;
                    let j = cells.iter().position(|c| c.0 == i);
                    s.push(match j {
                        Some(j) if hs >> j & 1 == 1 => (b'0' + cells[j].1) as char,
                        _ => {
                            if g.v[i] {
                                '#'
                            } else {
                                '.'
                            }
                        }
                    });
                }
                s.push('/');
            }
            return Some(Res { k, text: s });
        }
    }
    Some(Res { k: bound + 1, text: String::new() })
}

fn main() {
    let a: Vec<String> = std::env::args().collect();
    if a[1] == "check" {
        // minsearch check <ファイル> <上限 B> <余白> <スレッド数> [飛ばす面積の上限]
        // strip が出した SHAPE 行の形を、回転・裏返しでまとめてから厳密に調べる
        let bound: u32 = a[3].parse().unwrap();
        let m: usize = a[4].parse().unwrap();
        let th: usize = a[5].parse().unwrap();
        let skip: usize = a.get(6).map_or(0, |s| s.parse().unwrap());
        let mut set: HashSet<P> = HashSet::new();
        let mut lines = 0;
        for l in std::fs::read_to_string(&a[2]).unwrap().lines() {
            let t: Vec<&str> = l.split_whitespace().collect();
            if t.len() < 3 || t[0] != "SHAPE" {
                continue;
            }
            lines += 1;
            let mut p: P = vec![];
            for (y, r) in t[2].split(',').enumerate() {
                let r = u32::from_str_radix(r, 16).unwrap();
                for x in 0..32 {
                    if r >> x & 1 == 1 {
                        p.push((y as i8, x as i8));
                    }
                }
            }
            if p.len() > skip {
                set.insert(canon(&p));
            }
        }
        let mut list: Vec<P> = set.into_iter().collect();
        list.sort();
        let list = Arc::new(list);
        let next = Arc::new(AtomicUsize::new(0));
        let out: Arc<Mutex<(usize, usize, usize)>> = Arc::new(Mutex::new((0, 0, 0)));
        let mut hs = vec![];
        for _ in 0..th {
            let (list, next, out) = (list.clone(), next.clone(), out.clone());
            hs.push(std::thread::spawn(move || loop {
                let i = next.fetch_add(1, Ordering::Relaxed);
                if i >= list.len() {
                    break;
                }
                let r = minclue(&list[i], bound, m);
                let mut o = out.lock().unwrap();
                match r {
                    None => o.0 += 1,
                    Some(r) if r.k > bound => o.1 += 1,
                    Some(r) => {
                        o.2 += 1;
                        println!("FOUND area {} k {} {}", list[i].len(), r.k, r.text);
                    }
                }
            }));
        }
        for h in hs {
            h.join().unwrap();
        }
        let o = out.lock().unwrap();
        println!("CHECK lines {} distinct {} (area>{}) not-unique-even-with-all {} more-than-{} {} FOUND {}", lines, list.len(), skip, o.0, bound, o.1, o.2);
        return;
    }
    let amax: usize = a[1].parse().unwrap();
    let bound: u32 = a[2].parse().unwrap();
    let m: usize = a[3].parse().unwrap();
    let th: usize = a[4].parse().unwrap();
    let amin: usize = a.get(5).map_or(1, |s| s.parse().unwrap());
    let local = a.get(6).map_or(false, |s| s == "local");
    let mut cur: HashSet<P> = HashSet::new();
    cur.insert(vec![(0, 0)]);
    let t0 = std::time::Instant::now();
    for area in 1..=amax {
        if area > 1 {
            let mut nxt: HashSet<P> = HashSet::new();
            for p in &cur {
                let ps: HashSet<(i8, i8)> = p.iter().cloned().collect();
                for &(y, x) in p {
                    for (dy, dx) in N4 {
                        let c = (y + dy as i8, x + dx as i8);
                        if !ps.contains(&c) {
                            let mut q = p.clone();
                            q.push(c);
                            nxt.insert(canon(&q));
                        }
                    }
                }
            }
            cur = nxt;
        }
        if area < amin {
            continue;
        }
        let mut list: Vec<P> = cur
            .iter()
            .filter(|p| {
                let h = p.iter().map(|c| c.0).max().unwrap() as usize + 3;
                let w = p.iter().map(|c| c.1).max().unwrap() as usize + 3;
                let mut g = G { h, w, v: vec![false; h * w] };
                for &(y, x) in p.iter() {
                    g.v[(y as usize + 1) * w + x as usize + 1] = true;
                }
                g.valid()
            })
            .cloned()
            .collect();
        list.sort();
        let list = Arc::new(list);
        let next = Arc::new(AtomicUsize::new(0));
        let out: Arc<Mutex<(usize, Vec<u32>, Vec<(u32, String)>)>> = Arc::new(Mutex::new((0, vec![0; bound as usize + 2], vec![])));
        let mut hs = vec![];
        for _ in 0..th {
            let (list, next, out) = (list.clone(), next.clone(), out.clone());
            hs.push(std::thread::spawn(move || loop {
                let i = next.fetch_add(1, Ordering::Relaxed);
                if i >= list.len() {
                    break;
                }
                let r = if local { local_bound(&list[i], bound, m) } else { minclue(&list[i], bound, m) };
                if let Some(r) = r {
                    let mut o = out.lock().unwrap();
                    o.0 += 1;
                    o.1[r.k as usize] += 1;
                    if local {
                        o.2.push((r.k, r.text.clone()));
                    }
                    if r.k <= bound && !local {
                        println!("FOUND area {} k {} {}", list[i].len(), r.k, r.text);
                        o.2.push((r.k, r.text));
                    }
                }
            }));
        }
        for h in hs {
            h.join().unwrap();
        }
        let o = out.lock().unwrap();
        let hist: Vec<String> = o.1.iter().enumerate().filter(|(_, &c)| c > 0).map(|(k, c)| format!("{}{}:{}", if k as u32 > bound { ">" } else { "" }, if k as u32 > bound { bound } else { k as u32 }, c)).collect();
        println!("AREA {} regions {} full-unique {} min-clues {{{}}} t={:.0}s", area, list.len(), o.0, hist.join(" "), t0.elapsed().as_secs_f64());
        if local {
            let mut by: std::collections::BTreeMap<u32, (u32, u32, u32)> = Default::default();
            for (k, p) in &o.2 {
                let e = by.entry(p.parse().unwrap()).or_insert((u32::MAX, 0, 0));
                e.0 = e.0.min(*k);
                e.1 += 1;
                if *k <= 11 {
                    e.2 += 1;
                }
            }
            for (p, e) in by {
                println!("  perim {} shapes {} minLB {} LB<=11 {}", p, e.1, e.0, e.2);
            }
        }
    }
}
