# おまけ：ヒント 16 個以下の小さい盤面

輪の内側が 12 マス以下の形をすべて調べ、1 と 2 のヒントだけで答えの輪がただ 1 つに決まる最少のヒント数を、形ごとに求めました。最少が 16 個以下の形は 31 個あります。

本編の定理（最小は 12 個）の一部ではありません。小さい盤面がどのくらいあるかを見るための、おまけの資料です。

公開ページ（図入り）：<https://wand125.github.io/logic-puzzle-research/slitherlink-min-clues/small/>

## 盤面の一覧

ヒントの少ない順です。盤面は、ヒントのまわりに 1 マスの余白を付けて切り出しています。

| ヒントの個数 | 内側のマス数 | 盤の大きさ（横×縦） | puzz.link |
|---|---|---|---|
| 12 | 9 | 7×7 | <https://puzz.link/p?slither/7/7/obj212bg6bg121cjbm> |
| 14 | 7 | 8×7 | <https://puzz.link/p?slither/8/7/p11bhbci17ci122bi1bn> |
| 15 | 9 | 7×8 | <https://puzz.link/p?slither/7/8/obi12ch17ch121ch12cibm> |
| 15 | 9 | 8×7 | <https://puzz.link/p?slither/8/7/rbh1212ch66b1222bhbq> |
| 15 | 10 | 7×6 | <https://puzz.link/p?slither/7/6/n16bg2111c2111c6bn> |
| 15 | 11 | 8×6 | <https://puzz.link/p?slither/8/6/p6bh21121c2172ch6bn> |
| 15 | 11 | 7×8 | <https://puzz.link/p?slither/7/8/obi21ch26ch121ch12cibm> |
| 16 | 7 | 9×6 | <https://puzz.link/p?slither/9/6/q11bi6212ch1226bi11bo> |
| 16 | 8 | 9×6 | <https://puzz.link/p?slither/9/6/s11bh2117b12122bh6bq> |
| 16 | 8 | 8×7 | <https://puzz.link/p?slither/8/7/p6bh1212cg166b621bhbq> |
| 16 | 8 | 8×7 | <https://puzz.link/p?slither/8/7/q11bg1217bg112bg12cjbq> |
| 16 | 8 | 9×7 | <https://puzz.link/p?slither/9/7/q111bhbgci117cj122bj1bo> |
| 16 | 9 | 7×8 | <https://puzz.link/p?slither/7/8/o11bg61ch22bi21ch12cibm> |
| 16 | 9 | 7×8 | <https://puzz.link/p?slither/7/8/obi12ch1211cg121ch6cibm> |
| 16 | 9 | 8×8 | <https://puzz.link/p?slither/8/8/p6bh121ci712bh17bi6bjbn> |
| 16 | 10 | 8×7 | <https://puzz.link/p?slither/8/7/q11bh216bg61cg121ci6bo> |
| 16 | 10 | 8×7 | <https://puzz.link/p?slither/8/7/qbi2122bg21112bg62ckbn> |
| 16 | 10 | 8×7 | <https://puzz.link/p?slither/8/7/rbh1211ch612b1222bhbq> |
| 16 | 10 | 9×7 | <https://puzz.link/p?slither/9/7/q2cj126ci117cj122bj1bo> |
| 16 | 10 | 8×8 | <https://puzz.link/p?slither/8/8/qbi1212bibj17ci122bi1bn> |
| 16 | 11 | 8×7 | <https://puzz.link/p?slither/8/7/o6bi212bh262bi212bi2cn> |
| 16 | 11 | 8×7 | <https://puzz.link/p?slither/8/7/p6bh1212ch26cj11bh12cn> |
| 16 | 11 | 8×7 | <https://puzz.link/p?slither/8/7/q6bg12112bgbcg1212cjbo> |
| 16 | 11 | 7×8 | <https://puzz.link/p?slither/7/8/pbh21ch2111cg121ch6cibm> |
| 16 | 11 | 8×7 | <https://puzz.link/p?slither/8/7/rbh12121cg162c122bibq> |
| 16 | 11 | 9×7 | <https://puzz.link/p?slither/9/7/q2cj126bi172bi612bj2co> |
| 16 | 12 | 8×7 | <https://puzz.link/p?slither/8/7/p6bh121ch116cj11bh12cn> |
| 16 | 12 | 7×8 | <https://puzz.link/p?slither/7/8/obi211cg26bh121ch12cibm> |
| 16 | 12 | 8×7 | <https://puzz.link/p?slither/8/7/pbj212ch216ch1211bi2cn> |
| 16 | 12 | 8×7 | <https://puzz.link/p?slither/8/7/rbh12111c1611ch22bibp> |
| 16 | 12 | 8×8 | <https://puzz.link/p?slither/8/8/p6bh211ch21cbh17bj2bjbn> |

## 内側のマス数ごとの内訳

「全部置けば決まる形」は、1 と 2 を置けるマス全部に置くと答えが 1 つになる形の数です。右の列は、そのうち最少のヒント数がその個数の形の数です。

| 内側のマス数 | 形の数 | 全部置けば決まる形 | 12 個 | 13 個 | 14 個 | 15 個 | 16 個 | 17 個以上 |
|---|---|---|---|---|---|---|---|---|
| 7 | 107 | 2 | 0 | 0 | 1 | 0 | 1 | 0 |
| 8 | 363 | 8 | 0 | 0 | 0 | 0 | 4 | 4 |
| 9 | 1,248 | 43 | 1 | 0 | 0 | 2 | 3 | 37 |
| 10 | 4,460 | 162 | 0 | 0 | 0 | 1 | 5 | 156 |
| 11 | 16,094 | 587 | 0 | 0 | 0 | 2 | 6 | 579 |
| 12 | 58,937 | 2,256 | 0 | 0 | 0 | 0 | 5 | 2,251 |
| 計 | 81,209 | 3,058 | 1 | 0 | 1 | 5 | 24 | 3,027 |

内側が 6 マス以下の形（56 個）には、全部置いて決まる形がありません。

## この資料の読み方

- **範囲。**内側のマス数が 1〜12 の形（回転と裏返しで同じになるものは 1 つと数えます）。内側が 13 マス以上の形は調べていません。
- **載せている盤面。**形ごとに、最少のヒント数の盤面を 1 つだけ載せています。同じ形・同じ個数の別の置き方や、ヒントを足しただけの盤面は載せていません。
- **最少であること。**それより少ないヒントでは、どの置き方にも別の輪が残ることを、探索プログラム（本編の第 2 段と同じ `minsearch`）で確かめました。別の輪は実際に見つけたものなので、無限の方眼でも別の輪です。
- **答えが 1 つであること。**盤面のまわりに 3 マス、8 マス、15 マスの余白を付けた有限の盤で、答えが 1 つであることを確かめました。無限に広い方眼で答えが 1 つであることは、12 個の盤面のほかは証明していません。
- **13 個の盤面。**この範囲には、最少が 13 個の形はありませんでした。

## 調べ方

本編の探索プログラム（[../search](../search)）の `minsearch` を、形を内側のマス数の順に全部並べるモードで動かしました。

```sh
cd ../search
cargo build --release
./target/release/minsearch 14 16 3 6   # 内側 14 マスまで、ヒント 16 個まで、余白 3 マス、6 スレッド
```

内側 12 マスが終わったところで止めました。出力は [minsearch_output.txt](minsearch_output.txt) です。`FOUND area A k K 盤面` の行が、内側 A マスの形で最少が K 個の盤面です（`#` は内側でヒントのないマス、`/` は行の区切り）。`AREA` の行は、内側のマス数ごとのまとめです。内側 12 マスの計算には、Apple M1 の 6 スレッドで約 2 時間かかりました。

有限の盤での答えの数は、同じフォルダの `slither_minclue`（[../search/src/main.rs](../search/src/main.rs)）で数えました。
