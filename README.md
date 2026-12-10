# 論理パズルの研究

スリザーリンクなどの論理パズル（ペンシルパズル）について、数学的な問いを立てて調べた結果を置くリポジトリです。証明、計算に使ったプログラム、実行記録をまとめて公開し、第三者が確かめられるようにします。

*Research notes on logic puzzles (pencil puzzles such as Slitherlink): proofs, the programs used for computations, and their logs.*

公開ページ：<https://wand125.github.io/logic-puzzle-research/>

## 収録している結果

| フォルダ | 問い | 結果 | 確かめ方 |
|---|---|---|---|
| [slitherlink-min-clues/](slitherlink-min-clues/) | 1 と 2 だけのスリザーリンクを、無限の方眼で唯一解にするには、ヒントが何個必要か | 最小は 12 個（下界は再計算中。フォルダの README を参照） | 手による証明、Lean 4 による証明、計算機による全数調査 |

## 方針

- 結果ごとにフォルダを分けます。各フォルダの README に、主張、証明の構成、再現の手順、信頼性についての注意を書きます。
- 機械的に検証した部分と、人が読んで確かめる部分と、検証していないプログラムに頼る部分を、区別して書きます。
- 誤りの指摘や質問は Issue で受け付けます。

## 作者とライセンス

Hiroaki Hosono (wand125)。[MIT ライセンス](LICENSE)で公開します。
