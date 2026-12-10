# 1 と 2 だけのスリザーリンクの最小ヒント数は 12

**English summary.** Consider Slitherlink on the infinite square grid where every clue is 1 or 2. We show that a puzzle whose solution is unique needs at least 12 clues. That 12 is attained was already known: the 12-clue puzzle used here was found by fff, and is recorded, together with the problem, on a Scrapbox page of records collected by Nishinanntoka; see below. The proof has three parts: a hand proof that a 12-clue puzzle is unique, a Lean 4 proof that 11 or fewer clues force the loop into a bounding box with shorter side at most 8 and width + height at most 17, and an exhaustive computer search over all such loops. The Lean part is machine-checked. The search programs are not formally verified; their sources and logs are in this repository.

公開ページ：<https://wand125.github.io/logic-puzzle-research/slitherlink-min-clues/>

## 定理

無限に広い方眼の上のスリザーリンクを考えます。ヒントの数字は 1 と 2 だけとします。条件を満たす輪がただ 1 つに決まる盤面のヒントの数は、12 以上です。12 個の盤面は存在します。

```
. . . 1 .
1 2 1 2 .
. 1 . 1 .
. 2 1 2 1
. 1 . . .
```

この盤面の答えは、中央の 3×3 の正方形の輪です。

### 問題の出典と、上界の先行研究

- この問題は、[Nishinanntoka](https://note.com/nishinanntoka) さんの「にしなん記録室」のページ「[スリザーリンク](https://scrapbox.io/nishinanntoka/%E3%82%B9%E3%83%AA%E3%82%B6%E3%83%BC%E3%83%AA%E3%83%B3%E3%82%AF)」に、課題として載っています。にしなん記録室は、いろいろな人が出した記録を集めている場所です。課題は「出来るだけ少ないヒントで、1 と 2 しか使わず、サイズを無制限に拡大しても唯一解問題になるようにする」というものです。
- 上界の 12 個は、fff さん（[X](https://x.com/puzzlerfff)、[GitHub](https://github.com/fffpuzzle)、[logicpuzzle.app](https://logicpuzzle.app/member/fff)）が見つけたものです。上の盤面がその作品で、記録室には [12 個](http://pzv.jp/p.html?slither/11/11/zybk121cl6bl212bkbzw)として載っています。同じページには、34 個と 19 個の盤面も載っています。
- このリポジトリで新しく示したのは、12 個より少なくはできないことです。12 個の盤面が無限の方眼でも唯一解であることの、手による証明も付けました。

### 用語

- **輪**：方眼の辺をたどる、枝分かれも交差もない 1 本の閉じた線。
- **ヒント**：マスに書かれた数字。そのマスの 4 辺のうち、輪が通る辺の本数を表す。数字のないマスには制限がない。
- **無限に広い方眼**：盤の端がない。輪はヒントからどれだけ離れた場所を通ってもよい。有限の盤では、盤の端が輪を制限します。ここで扱うのは、端による制限を使わない場合です。

## 証明の構成

| 部分 | 主張 | 確かめ方 | 場所 |
|---|---|---|---|
| 1 | 上の 12 ヒントの盤面は唯一解である | 手による証明 | [docs/upper_bound.md](docs/upper_bound.md) |
| 2 | ヒントが 11 個以下で唯一解なら、答えの輪を囲む長方形は、短いほうの辺が 8 以下で、縦 + 横が 17 以下である | Lean 4 による機械的な証明 | [lean/](lean/) |
| 3 | そのような大きさの輪は、どれも 11 個以下のヒントでは唯一解にならない | 計算機による全数調査 | [search/](search/)、[results/](results/) |

部分 2 と 3 から、11 個以下では唯一解にならないことが分かります。部分 1 と合わせて、最小は 12 です。

### 部分 2：大きさの上限

ヒントが n 個、そのうち 1 が n₁ 個で、答えの輪がただ 1 つに決まるとします。輪を囲む長方形の横を w マス、縦を h マスとすると、次が成り立ちます。

```
2(w + h) + 8 + n₁ ≤ 4n        n₁ ≥ 1
```

したがって w + h ≤ 2n − 5 です。n ≤ 11 なら w + h ≤ 17 で、短いほうの辺は 8 以下です。

証明の考え方は、輪の一部を消して、遠回りの線でつなぎ直した「別の輪」を数えることです。どの別の輪も、どれかのヒントで否定されなければなりません。1 個のヒントが否定できる別の輪の数には限りがあるので、輪が大きいとヒントが足りなくなります。図入りの説明は [docs/guide.pdf](docs/guide.pdf) にあります。Lean の定理の一覧とモデルの定義は [lean/README.md](lean/README.md) にあります。

### 部分 3：全数調査

輪を回転して、短いほうの辺を横にします。調べる範囲は、幅 W が 1〜8、高さが W 以上 17 − W 以下の輪です。幅ごとに、次の 2 段で調べます。

**第 1 段（`strip`）**：輪の内側の形を、上から 1 行ずつ決めていきます。数行より上の部分は形が確定しているので、そこで数マスの内と外を入れ替えた「局所の別の輪」は、最終的な形に対しても別の輪になります。これらをすべて否定するのに必要なヒントの置き方を、行を進めながら持ち回ります。必要なヒントが 11 個を超えた時点で、その先の形はすべて捨てます。部分 2 の不等式から決まる「1 のヒントの数の上限」も、ここで使います。最後まで残った形を書き出します。

**第 2 段（`minsearch check`）**：残った形を、回転と裏返しでまとめます。形ごとに、次のどちらかを確かめます。

- 1 か 2 を置けるマスすべてに置いても、答えが 2 つ以上ある。
- どの 11 個以下の置き方にも、否定できない別の輪が残る。別の輪は、SAT ソルバーで実際に見つけたものを使います。

別の輪は有限の盤（形の周りに 3 マスの余白）の中で探します。有限の盤の中の輪は、無限の方眼でも輪です。したがって、ここで「不可能」と判定された形は、無限の方眼でも不可能です。

### 結果

<!--RESULTS-BEGIN-->
| 幅 | 高さ | 第 1 段で調べた途中の形 | 第 1 段で残った形 | 回転と裏返しでまとめた数 | 全部置いても唯一でない | 12 個以上必要 | 11 個以下で可能 |
|---|---|---|---|---|---|---|---|
| 1 | 1〜16 | 16 | 11 | 11 | 11 | 0 | 0 |
| 2 | 2〜15 | 3,990 | 487 | 235 | 200 | 35 | 0 |
| 3 | 3〜14 | 255,046 | 3,390 | 1,653 | 1,498 | 155 | 0 |
| 4 | 4〜13 | 3,983,009 | 6,230 | 2,888 | 2,507 | 381 | 0 |
| 5 | 5〜12 | 37,409,701 | 663 | 371 | 300 | 71 | 0 |
| 6 | 6〜11 | 189,418,924 | 0 | 0 | 0 | 0 | 0 |
| 7 | 7〜10 | 847,729,031 | 0 | 0 | 0 | 0 | 0 |
| 8 | 8〜9 | 695,449,255 | 0 | 0 | 0 | 0 | 0 |

実行記録は [results/](results/) にあります。
<!--RESULTS-END-->

11 個以下のヒントで唯一解になる形は、どの幅でも見つかりませんでした。

## 再現の手順

### Lean の証明

[elan](https://github.com/leanprover/elan) が必要です。

```sh
cd lean
lake exe cache get
lake build
```

### 全数調査

Rust（cargo）と C++ コンパイラが必要です。

```sh
cd search
cargo build --release

# 幅 W の第 1 段。引数は 幅、ヒントの上限、0、スレッド数、1、高さの上限（17 − W）、途中経過の記録ファイル
./target/release/strip 5 11 0 8 1 12 r_w5.state > r_w5.txt

# 第 2 段。引数は 第 1 段の出力、ヒントの上限、余白、スレッド数、0
./target/release/minsearch check r_w5.txt 11 3 8 0
```

第 2 段の最後の行が `FOUND 0` なら、その幅には 11 個以下の盤面がありません。

`strip` は中断できます。同じ引数でもう一度起動すると、記録ファイルを読んで続きから始めます。環境変数 `SPLIT=2` を付けると、終わっていない単位をさらに細かく分けて並列に計算します。

12 ヒントの盤面を有限の盤で確かめるには、`python3 ub.py` を実行します（5×5 から 41×41 までの盤で答えの数を数えます）。

## 確かさについて

- **部分 1** は短い場合分けで、手で追えます。
- **部分 2** は Lean 4 で検証済みです。`sorry` はなく、依存する公理は標準の 3 つ（`propext`、`Classical.choice`、`Quot.sound`）だけです。定理の意味は [lean/Cutoff/Model.lean](lean/Cutoff/Model.lean) の定義で決まります。
- **部分 3** のプログラムそのものは、形式的には検証していません。実装は 1 つだけで、別の実装による照合はしていません。第 2 段は SAT ソルバー（[cspuz_core](https://github.com/semiexp/cspuz_core)）の答えに依存します。
- ただし、プログラムが前提にしている数学の事実は、Lean の定理として示しています（[lean/README.md](lean/README.md) の「探索プログラムとの対応」）。
  - 調べる範囲：盤面かその転置を取れば、幅が 1 以上 8 以下、高さが幅以上、縦 + 横が 17 以下になり、1 のヒントの数も上から抑えられること（`search_range'`）。左右を反転した盤面も唯一解で、大きさとヒントの数が変わらないこと（`unique_mirror`）。
  - 内側の形と輪の対応：輪の辺は内外の境目と一致し、内側の形が輪を決めること。内側のマスは輪を囲む長方形にちょうど収まること。市松模様の並びは現れないこと。
  - マスの入れ替え：プログラムの判定条件を満たすマスを順に入れ替えた形は、また 1 本の輪の内側になること。唯一解なら、どの入れ替えも、どこかのヒントのマスで周りの辺の本数を変えること（`flips_blocked`）。
- 次の点は、人が読んで確かめる部分です：プログラムのコードが上の定理のとおりに書かれていること、輪の内側がひと続きで穴がないこと（プログラムはそのような形だけを数え上げます）。
- 誤りを見つけた場合は、Issue でお知らせください。

## 経緯と謝辞

- fff さんには、証明のレビューとアドバイスをいただきました（輪を囲む長方形の横の長さと縦の長さの和に着目する点など）。
- 部分 2 の証明の骨組みと Lean による形式化は、OpenAI の Codex との対話で得ました。部分 1 の証明も同様です。
- 探索プログラムと資料は、Anthropic の Claude との対話で作りました。
- SAT ソルバーによるスリザーリンクの答えの列挙には、semiexp 氏の [cspuz_core](https://github.com/semiexp/cspuz_core) を使っています。

## 作者

Hiroaki Hosono (wand125)
