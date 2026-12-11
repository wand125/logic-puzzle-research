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

## 探索プログラムとの対応

探索プログラム（[../search](../search)）は、輪そのものではなく「輪の内側のマスの集まり」を扱います。プログラムが前提にしている事実を、同じモデルの上で定理にしたものが [Bridge/](Bridge) にあります。`C.Inside c` は、マス c が輪 C の内側にあることです。

**内側の形と輪の対応**（[Bridge/Adjacent.lean](Bridge/Adjacent.lean)、[Bridge/Block.lean](Bridge/Block.lean)、[Bridge/Box.lean](Bridge/Box.lean)）

```lean
-- 隣り合う 2 マスの内外が違うことと、間の辺が輪の辺であることは同じ
theorem Cycle.inside_right (a b : ℤ) :
    (C.Inside (a, b) ↔ ¬ C.Inside (a+1, b)) ↔ Edge.ver (a+1) b ∈ C.edges
theorem Cycle.inside_up (a b : ℤ) :
    (C.Inside (a, b) ↔ ¬ C.Inside (a, b+1)) ↔ Edge.hor a (b+1) ∈ C.edges

-- マスの周りの輪の辺の本数は、内外が違う上下左右のマスの数
theorem Cycle.count_eq_oppCount (c : Cell) : C.count c = oppCount C.Inside c

-- 内側の形が同じ輪は、同じ辺の集合を持つ
theorem Cycle.edges_eq_of_inside {C C' : Cycle} (h : ∀ q, C'.Inside q ↔ C.Inside q) :
    C'.edges = C.edges

-- 内側のマスは輪を囲む長方形に収まり、長方形の 4 つの端の列と行に内側のマスがある
theorem Cycle.inside_box {c : Cell} (h : C.Inside c) : c ∈ C.boundingBox
theorem Cycle.inside_left : ∃ y, C.Inside (C.lo Prod.fst, y)
theorem Cycle.inside_right_col : ∃ y, C.Inside (C.hi Prod.fst - 1, y)
theorem Cycle.inside_bottom : ∃ x, C.Inside (x, C.lo Prod.snd)
theorem Cycle.inside_top : ∃ x, C.Inside (x, C.hi Prod.snd - 1)

-- 2×2 の中で内と外が斜めに向かい合う並び（市松模様）は現れない
theorem Cycle.no_checkerboard (vx vy : ℤ) :
    ¬ ((C.Inside (vx-1, vy-1) ↔ ¬ C.Inside (vx, vy-1)) ∧ (C.Inside (vx-1, vy) ↔ ¬ C.Inside (vx, vy))
      ∧ (C.Inside (vx, vy-1) ↔ ¬ C.Inside (vx, vy)))
```

**内側と外側のつながり**（[Bridge/Connected.lean](Bridge/Connected.lean)）

プログラムは、内側がひと続きで穴がない形だけを数え上げます。`Conn S c d` は、S に入るマスだけを上下左右にたどって c から d へ行けることです。

```lean
-- 内側はひと続き
theorem Cycle.inside_connected {c d : Cell} (hc : C.Inside c) (hd : C.Inside d) :
    Conn C.Inside c d

-- 外側もひと続き（内側に穴がない）
theorem Cycle.outside_connected {c d : Cell} (hc : ¬ C.Inside c) (hd : ¬ C.Inside d) :
    Conn (fun q => ¬ C.Inside q) c d
```

**マスの入れ替え**（[Bridge/Flip.lean](Bridge/Flip.lean)、[Bridge/Block.lean](Bridge/Block.lean)）

プログラムは、マス 1 つの内外を入れ替えても形が 1 本の輪のままかどうかを、周りの 8 マスで判定します。8 マスを一周したとき、内側の連なりと外側の連なりがちょうど 1 つずつあり、どちらも上下左右のマスを含む、という条件です。`SimpleFlip I p` はこの条件です。

```lean
-- 条件を満たすマスを入れ替えた形は、別の輪の内側になっている
theorem Cycle.flip_inside (p : Cell) (h : SimpleFlip C.Inside p) :
    ∃ C' : Cycle, (∀ q, C'.Inside q ↔ (C.Inside q ↔ q ≠ p)) ∧ C'.edges ≠ C.edges ∧
      C'.edges = symmDiff C.edges (Cell.sides p)

-- 順に入れ替えていっても同じ
theorem Cycle.flip_seq (l : List Cell) (h : FlipSeq C.Inside l) :
    ∃ C' : Cycle, ∀ q, C'.Inside q ↔ flips C.Inside l q

-- 探索が使う原理：唯一解なら、どの入れ替えの列（同じマスを 2 度使わない）も、
-- どこかのヒントのマスで、内外が違う上下左右のマスの数を変える。
-- そのヒントのマスでは、もとの数は 1 か 2
theorem flips_blocked {P : Puzzle} {C : Cycle} (hu : UniqueSolution P C) (l : List Cell)
    (hl : l ≠ []) (hn : l.Nodup) (hf : FlipSeq C.Inside l) :
    ∃ c ∈ P.cells, oppCount (flips C.Inside l) c ≠ oppCount C.Inside c ∧
      (oppCount C.Inside c = 1 ∨ oppCount C.Inside c = 2)
```

**左右の反転と幅**（[Bridge/Mirror.lean](Bridge/Mirror.lean)）

```lean
-- 左右を反転した盤面も唯一解。幅、高さ、ヒントの数、1 のヒントの数は変わらない
theorem unique_mirror {P : Puzzle} {C : Cycle} (h : UniqueSolution P C) :
    UniqueSolution P.mirror C.mirror
theorem Cycle.width_mirror (C : Cycle) : C.mirror.width = C.width
theorem Cycle.height_mirror (C : Cycle) : C.mirror.height = C.height
theorem Puzzle.size_mirror (P : Puzzle) : P.mirror.size = P.size
theorem oneCount_mirror (P : Puzzle) : oneCount P.mirror = oneCount P

-- 幅と高さは 1 以上
theorem Cycle.one_le_width (C : Cycle) : 1 ≤ C.width
theorem Cycle.one_le_height (C : Cycle) : 1 ≤ C.height
```

`search_range'` は、`search_range` に `1 ≤ C'.width` を加えたものです。

**通路のつなぎ直し**（[Bridge/Reconnect.lean](Bridge/Reconnect.lean)）

プログラムは、幅 1 マスの通路を 1 マス切り、近くの別のマスでつなぎ直す入れ替えも枝刈りに使います。1 手目で輪が 2 本に分かれるので、`flips_blocked`（どの手も輪を 1 本に保つ場合）は当てはまりません。この入れ替えは別の定理にしています。

`nb c n` は、マス c の n 番目の辺（下、右、上、左の順）の向こう側のマスです。`C.Rest u q` は、q が u と同じ側にあって u と異なること、つまり u を入れ替えた後もその側に残るマスであることです。

```lean
-- u は、向かい合う 2 つの隣が自分と同じ側、残りの 2 つの隣が反対側にある（通路のマス）。
-- g は反対側のマスで、u を入れ替えた後、向かい合う 2 つの隣が u の側に残り、残りの 2 つの隣は残らない。
-- g のその 2 つの隣が、u の 2 つの隣に 1 つずつ、u を通らずに同じ側でつながっている。
-- このとき、u と g を入れ替えた形は、別の輪の内側になっている
theorem Cycle.reconnect (C : Cycle) (u g : Cell) (s t : ℕ)
    (h0 : C.Inside (nb u s) ↔ ¬ C.Inside u) (h2 : C.Inside (nb u (s+2)) ↔ ¬ C.Inside u)
    (h1 : C.Inside (nb u (s+1)) ↔ C.Inside u) (h3 : C.Inside (nb u (s+3)) ↔ C.Inside u)
    (hgu : g ≠ u) (hg : C.Inside g ↔ ¬ C.Inside u)
    (q0 : Rest C u (nb g t)) (q2 : Rest C u (nb g (t+2)))
    (r1 : ¬ Rest C u (nb g (t+1))) (r3 : ¬ Rest C u (nb g (t+3)))
    (k0 : Conn (Rest C u) (nb g t) (nb u (s+1)))
    (k2 : Conn (Rest C u) (nb g (t+2)) (nb u (s+3))) :
    ∃ C' : Cycle, (∀ q, C'.Inside q ↔ flips C.Inside [u, g] q) ∧ C'.edges ≠ C.edges

-- 探索が使う形：唯一解なら、このつなぎ直しも、どこかのヒントのマスで数を変える
theorem reconnect_blocked {P : Puzzle} {C : Cycle} (hu : UniqueSolution P C) (u g : Cell) (s t : ℕ)
    … （仮定は Cycle.reconnect と同じ） :
    ∃ c ∈ P.cells, oppCount (flips C.Inside [u, g]) c ≠ oppCount C.Inside c ∧
      (oppCount C.Inside c = 1 ∨ oppCount C.Inside c = 2)

-- 候補が 2 つの形：g1 の片側は u の一方の隣に、g2 の片側は u のもう一方の隣につながり、
-- g1 と g2 の残りの側どうしがつながっている。このとき、g1 か g2 のどちらかでつなぎ直せるので、
-- どこかのヒントのマスで、g1 でのつなぎ直しか g2 でのつなぎ直しが数を変える
theorem reconnect_two_blocked {P : Puzzle} {C : Cycle} (hu : UniqueSolution P C)
    (u g1 g2 : Cell) (s t1 t2 : ℕ) … :
    ∃ c ∈ P.cells, (oppCount (flips C.Inside [u, g1]) c ≠ oppCount C.Inside c ∨
        oppCount (flips C.Inside [u, g2]) c ≠ oppCount C.Inside c) ∧
      (oppCount C.Inside c = 1 ∨ oppCount C.Inside c = 2)
```

証明は、輪を実際に切ってつなぐ形で進みます。u の 2 辺を外して残りの 2 辺を足すと、頂点を共有しない 2 本の輪になります（`Cycle.split`）。g の向かい合う 2 辺がその 2 本に 1 本ずつ乗っていれば、g の 4 辺を入れ替えて 1 本の輪にできます（`Cycle.join`）。g の 2 辺が別々の輪に乗ることは、つながりの仮定から出ます。

**定理にしていないこと**

- プログラムのコードが、上の定理のとおりに書かれていること。Lean が検証するのは数学の主張で、Rust のコードではありません。この箇所は、レビューを行っています。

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
'Cutoff.Cycle.flip_inside' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cutoff.flips_blocked' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cutoff.unique_mirror' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cutoff.Cycle.inside_box' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cutoff.Cycle.no_checkerboard' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cutoff.Cycle.inside_connected' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cutoff.Cycle.outside_connected' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cutoff.Cycle.reconnect' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cutoff.reconnect_blocked' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cutoff.reconnect_two_blocked' depends on axioms: [propext, Classical.choice, Quot.sound]
```

`lake env leanchecker --verbose SumBound` と `lake env leanchecker --verbose Cutoff` による再検査も通っています。
