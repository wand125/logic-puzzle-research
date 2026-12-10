// stdin: 1 行 1 問「H W MAX 盤面」。盤面は H*W 文字（. は空き、0〜4 はヒント）。
// stdout: 答えごとに内側のマスを 0/1 で H*W 文字、最後に「END 個数」。
use cspuz_rs_puzzles::puzzles::slitherlink::enumerate_answers_slitherlink;
use std::io::{self, BufRead, Write};

fn main() {
    let stdin = io::stdin();
    let out = io::stdout();
    let mut out = out.lock();
    for line in stdin.lock().lines() {
        let line = line.unwrap();
        let t: Vec<&str> = line.split_whitespace().collect();
        if t.len() < 4 {
            continue;
        }
        let h: usize = t[0].parse().unwrap();
        let w: usize = t[1].parse().unwrap();
        let max: usize = t[2].parse().unwrap();
        let b = t[3].as_bytes();
        assert_eq!(b.len(), h * w);
        let clues: Vec<Vec<Option<i32>>> = (0..h)
            .map(|y| {
                (0..w)
                    .map(|x| match b[y * w + x] {
                        b'.' => None,
                        c => Some((c - b'0') as i32),
                    })
                    .collect()
            })
            .collect();
        let answers = enumerate_answers_slitherlink(false, &clues, max);
        for a in &answers {
            let mut s = String::with_capacity(h * w);
            for y in 0..h {
                let mut inside = false;
                for x in 0..w {
                    if a.vertical[y][x] {
                        inside = !inside;
                    }
                    s.push(if inside { '1' } else { '0' });
                }
            }
            writeln!(out, "{}", s).unwrap();
        }
        writeln!(out, "END {}", answers.len()).unwrap();
        out.flush().unwrap();
    }
}
