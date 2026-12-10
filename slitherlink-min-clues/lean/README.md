# Lean 4 による大きさの上限の証明

1 と 2 だけのスリザーリンクで、無限の方眼でも答えがただ 1 つに決まるなら、答えの輪の大きさはヒントの数で抑えられる、という定理の機械的な証明です。

- 定理の一覧：[SumBound.lean](SumBound.lean)
- 言葉による証明（英語）：[SUM_BOUND.md](SUM_BOUND.md)
- 図入りの解説（日本語）：[../docs/guide.pdf](../docs/guide.pdf)

## 定理

名前空間は `Cutoff` です。`P.size` はヒントの数、`oneCount P` は 1 のヒントの数、`C.width` と `C.height` は輪を囲む長方形の横と縦（マス数）です。

```lean
def oneCount (P : Puzzle) : ℕ := (P.cells.filter (fun c => P.label c = .one)).card

theorem sum_bound_ones {P : Puzzle} {C : Cycle} (hu : UniqueSolution P C) :
    2*(C.width + C.height) + 8 + oneCount P ≤ 4*P.size

theorem sum_bound {P : Puzzle} {C : Cycle} (hu : UniqueSolution P C) :
    C.width + C.height + 5 ≤ 2*P.size

theorem eleven_sum_bound {P : Puzzle} {C : Cycle} (hu : UniqueSolution P C) (hn : P.size ≤ 11) :
    C.width + C.height ≤ 17 ∧ min C.width C.height ≤ 8

theorem eleven_five_ones {P : Puzzle} {C : Cycle} (hu : UniqueSolution P C)
    (hn : P.size ≤ 11) (h1 : 5 ≤ oneCount P) :
    C.width + C.height ≤ 15 ∧ min C.width C.height ≤ 7

theorem width_eight_cases {P : Puzzle} {C : Cycle} (hu : UniqueSolution P C)
    (hn : P.size ≤ 11) (hw : 8 ≤ min C.width C.height) :
    P.size = 11 ∧ min C.width C.height = 8 ∧
      ((max C.width C.height = 8 ∧ oneCount P ≤ 4) ∨
       (max C.width C.height = 9 ∧ oneCount P ≤ 2))
```

探索の範囲を定める定理は [Bridge/Range.lean](Bridge/Range.lean) にあります。

```lean
theorem search_range {P : Puzzle} {C : Cycle} (hu : UniqueSolution P C) (hn : P.size ≤ 11) :
    ∃ (P' : Puzzle) (C' : Cycle),
      ((P' = P ∧ C' = C) ∨ (P' = P.swap ∧ C' = C.swap)) ∧
      UniqueSolution P' C' ∧ P'.size = P.size ∧ oneCount P' = oneCount P ∧
      C'.width ≤ C'.height ∧ C'.width ≤ 8 ∧ C'.width + C'.height ≤ 17 ∧
      2*(C'.width + C'.height) + 8 + oneCount P' ≤ 4*P'.size
```

11 個以下のヒントで唯一解になる盤面があれば、その盤面か、縦と横を入れ替えた盤面は、探索プログラムが調べる範囲（幅 8 以下、高さが幅以上で 17 − 幅 以下）に入る、という意味です。最後の不等式は、プログラムが 1 のヒントの数を制限するのに使っています。

先に証明した弱い形（縦も横も 7n/6 − 1 以下）は [Cutoff.lean](Cutoff.lean) の `bounding_box_cutoff` です。

## モデル

定義は [Cutoff/Model.lean](Cutoff/Model.lean) にあります。定理の意味はこの定義で決まるので、証明を信頼する前に読む価値があるのはこのファイルです。

- 頂点は整数の組です。マスは左下の頂点で表します。
- `Cycle` は、異なる頂点を一巡する順に並べたもので、隣どうし（最後と最初も）が方眼の辺で結ばれています。
- `Puzzle` は、有限個のマスと、各マスの数字（1 か 2）です。
- 輪がヒントを満たすとは、そのマスの 4 辺のうち輪の辺の本数が数字と一致することです。
- `UniqueSolution P C` は、C が P を満たし、P を満たすどの輪も C と同じ辺の集合を持つことです。比べる相手は、無限の方眼の上のすべての輪です。
- 幅と高さは、輪の頂点の座標の最大と最小の差です。

## 証明の構成

| 段 | Lean の宣言 |
| --- | --- |
| 2 つの接点の間を消し、2 本の平行な半直線と遠くの枠でつないだ輪は、別の輪になる | `two_ray_alternative`（[Cutoff/Detour.lean](Cutoff/Detour.lean)） |
| 2 に当たる半直線には、専用の 1 点だけのギャップがある | `Cycle.other_rung`、`Cycle.hit_two_pocket`（[SumBound/Geometry.lean](SumBound/Geometry.lean)） |
| ギャップへの割り当ては半直線ごとに異なる | `slot_injective`（[SumBound/Slots.lean](SumBound/Slots.lean)） |
| 割り当てられなかった接点を 1 のヒントに請求する | `hard_root`、`axis_count`（[SumBound/Count.lean](SumBound/Count.lean)） |
| 左右の壁が 1 つずつ節約する | `Wall.outer_coupon`、`Wall.marked_wall`（[SumBound/Walls.lean](SumBound/Walls.lean)）、`Wall.missing_slot`、`axis_with_walls`（[SumBound/WallCount.lean](SumBound/WallCount.lean)） |
| 2 のヒントだけの盤面には、ストライプ模様の別解がある | `Stripes.must_have_one`（[SumBound/Stripes.lean](SumBound/Stripes.lean)） |
| 縦と横を入れ替えて足す | `soft_swap`（[SumBound/Orientation.lean](SumBound/Orientation.lean)）、`roots_pairs`、`sum_bound_ones`（[SumBound.lean](SumBound.lean)） |

## 確かめ方

Lean 4.29.0-rc8 と、[lake-manifest.json](lake-manifest.json) で固定した Mathlib を使います。[elan](https://github.com/leanprover/elan) を入れてから、このフォルダで次を実行します。

```sh
lake exe cache get   # Mathlib のコンパイル済みファイルを取得
lake build
```

`sorry`、`admit`、`axiom`、`native_decide` は使っていません。主な定理が依存する公理は、Lean の標準の 3 つだけです。

```text
'Cutoff.sum_bound_ones' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cutoff.sum_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cutoff.eleven_sum_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cutoff.eleven_five_ones' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cutoff.width_eight_cases' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cutoff.search_range' depends on axioms: [propext, Classical.choice, Quot.sound]
```

`lake env leanchecker --verbose SumBound` と `lake env leanchecker --verbose Cutoff` による再検査も通っています。
