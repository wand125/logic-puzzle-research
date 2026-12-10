# A joint Slitherlink bound

For a uniquely solvable puzzle with \(n\) clues of value 1 or 2, let \(w,h\) be the cell dimensions of its solution's bounding box. Then
\[
\boxed{w+h+5\le 2n.}
\]
In particular, \(n\le11\) gives \(w+h\le17\) and \(\min(w,h)\le8\). Eight is the largest smaller side permitted by this bound. A strip search up to width 8 therefore covers every candidate after rotation. That search has been completed and found no puzzle with eleven or fewer clues (see the top-level README).

## Proved refinement

Let \(n_1\) and \(n_2\) count the clues of each value. The stronger bound is
\[
\boxed{2(w+h)+8\le 3n_1+4n_2 = 4n-n_1.} \tag{1}
\]
A unique puzzle has at least one 1. Rounding (1) gives the stated bound. For \(n\le11\), a solution with at least five 1s has \(w+h\le15\), hence smaller side at most 7. The only boxes beyond width 7 are, up to rotation, \(8\times8\) and \(8\times9\). Both require exactly eleven clues. The square allows at most four 1s and the rectangle at most two.

### 1. The ray and gap facts used

Work first with vertical rays. Every vertical vertex line between the two extreme lines meets the cycle by unit-step continuity. On an interior line a single vertex cannot be the only crossing, since deleting it leaves a connected path containing vertices on both sides. An extreme line also has at least two vertices. If it had only one, both cycle neighbors of that vertex would have to be its single inward horizontal neighbor. Thus the highest and lowest vertices on each line are distinct, giving \(m=2(w+1)\) contacts.

Send a ray upward from each highest contact and downward from each lowest. Distinct rays are disjoint, and each meets the cycle only at its start. Given two contacts, keep either old arc between them, take the two rays out to a rectangular frame strictly beyond the cycle and all clue sides, and connect them on the frame. This is a different simple cycle. The change at a clue is its gain on the two rays minus its loss on the removed arc. Uniqueness requires some clue with unequal gain and loss. [Original two-ray proof, §1](informal_proof.md)

Mark every old edge used by a clue. Write \(f\) for the number of distinct marks. If there is just one mark, every clue is a 1 in one of the two cells incident to that edge. Put a \(3\times3\) square on either side of the edge, with the edge in the middle of a side. Both squares give count 1 at both cells. With zero marks the puzzle is empty and the same two squares suffice. Thus uniqueness gives \(f\ge2\). Cutting at the marks leaves \(f\) gaps, including the singleton vertex between successive marked edges. [Two-mark lemma](Cutoff/Marks.lean)

Call the following assignments ordinary. A ray with no clue incidence can occupy the gap containing its contact. A ray that hits only one clue can occupy the gap *across* an incident marked edge if this edge is marked only by that clue. In the latter case the ray adds one side and crossing the edge removes one side of the same clue. Each gap can receive at most one distinct ordinarily assigned contact. Indeed, if two contacts occupy the same gap, remove the arc through the gap, including just the crossed mark at each shifted endpoint. The two-ray alternative preserves all clues. This applies also to singleton gaps. [Formal gap lemma](Cutoff/Gaps.lean)

### 2. A place for every ray that hits a 2

A vertical ray hits a cell only on one of its two vertical sides. An edge on a ray is unused, and the only cycle vertex on the ray is its contact. No ray can use a side whose two endpoints are on the cycle. Thus a 2 hit by a ray has adjacent used sides. With both vertical sides used there would be no available side, and with both horizontal sides used both endpoints of each vertical side would be on the cycle. Its one unused vertical side can be hit by only one ray.

Let \(v\) be the common vertex of the two used sides of this 2. **It is not a vertical contact.** To see this, reflect the picture so the cell is \([x,x+1]\times[y,y+1]\), its bottom and left edges are used, and the ray hits the right edge. The ray must start at \((x+1,y)\) and point up, since this vertex is on the cycle. The vertical cut at \(x+1/2\) crosses another horizontal cycle edge. A closed traversal must cross back after crossing from one half-plane to the other. This other edge is at a height strictly below \(y\), since its endpoint on \(x+1\) cannot lie above the upward contact. Its endpoint on \(x\) is below \(v=(x,y)\), while the used left side has an endpoint above \(v\).

The two used edges are consecutive at \(v\). Reserve their singleton gap for the unique ray that hits this 2. Any ordinary assignment to that gap must enter across one of its two marks, because its central vertex is not a contact. Such an assignment must restore an incidence of this very 2, hence is the same ray. Two reservations at the same gap likewise refer to the same cell, since two distinct unit cells cannot share two edges. If a ray qualifies for more than one gap, choose any one. All assigned contacts still occupy distinct gaps. Call a gap *available* if it admits either an ordinary assignment or this reservation, and let \(g_v\) be the number of available gaps for vertical rays. [Ray geometry](SumBound/Geometry.lean) · [Gap assignments](SumBound/Slots.lean)

### 3. Count the remaining contacts

For vertical rays, call a 1 *soft* if its old edge is horizontal and *hard* if its old edge is vertical. A ray hitting a soft 1 uses its first edge, since the side it hits has an endpoint on the old horizontal edge.

Define two sets of 1s, separately for each direction.

- Put a soft 1 in \(A_v\) if the cell immediately to its left is also a soft 1 and their common vertical side lies on a vertical ray. For horizontal rays, \(A_h\) is the rotated definition. Its distinguished cell has its partner immediately below it.
- Put a hard 1 in \(B_v\) if it does not belong to \(A_h\). Write \(B'_v\) for the members actually hit by some vertical ray. Define \(B_h\) by interchanging coordinates.

**Any vertical ray hitting a hard 1 hits a member of \(B'_v\).** Choose the lowest hard 1 it hits, at cell \(q\). Suppose \(q\in A_h\). The cell below it is another hard 1, and their common horizontal side lies on a horizontal ray. The endpoint of the common side on \(q\)'s old vertical edge is on the cycle. The opposite endpoint is therefore strictly along the horizontal ray and cannot be on the cycle. This opposite endpoint is the *lower* endpoint of the vertical side on which our vertical ray hits \(q\). The vertical ray must contain the edge immediately below as well, since it could stop there only at a cycle vertex. It therefore hits the lower hard 1, contrary to the choice of \(q\). A hard 1 can be charged by at most one vertical ray, namely the ray using the side opposite its used edge.

Let \(d_H\) count horizontal old edges marked by two clues. A contact with no available assignment can now be charged as follows.

- If it hits a hard 1, charge the lowest such 1 on its ray, a member of \(B'_v\).
- If it hits two soft 1s, charge the right-hand cell in the pair. Both cells flank the same first edge, so the charged cell belongs to \(A_v\). Its left side identifies the ray uniquely.
- Otherwise it hits exactly one soft 1. It must hit something, and a hit on a 2 would have received a reservation. The ray starts at an endpoint of the 1's old horizontal edge. That edge must be shared, or the ordinary assignment across it would work. Charge the endpoint of the shared horizontal edge. Each such edge has only two endpoints, each the contact of at most one vertical ray.

Consequently
\[
m\le g_v+|B'_v|+|A_v|+2d_H. \tag{2}
\]
[Axis count](SumBound/Count.lean)

### 4. The two extreme vertical sides each save one

We claim
\[
(f-g_v)+(|B_v|-|B'_v|)\ge2. \tag{3}
\]
Consider the leftmost vertex line \(x=L\). Any clued cell in the column immediately to its left must be a 1 using its right side. Its other vertical side lies beyond all the cycle's vertex lines, so it is a hard 1 missed by every vertical ray. Choose the lowest clue in this exterior column if there is one. It has no clue immediately below, so it belongs to \(B_v\setminus B'_v\) and pays one unit in (3).

Suppose that exterior column has no clue. Every old vertical edge on the wall must then be marked by its cell just to the right. In fact, send two horizontal rays left from the endpoints and remove the single edge. Neither ray gains a clue side. Any clued cell hit would have to be in that exterior column, since a clue needs an old edge and no cell further left has one. The single edge must therefore be marked to block the alternative.

Let \((L,l)\) and \((L,t)\) be the lowest and highest cycle vertices on the wall. At the lower vertex the cycle uses the edges up and right, and at the upper vertex it uses the edges down and right. These are the only two available at each vertex. Thus \((L+1,l)\) and \((L+1,t)\) are both old vertices. For **every** used vertical wall edge, its inner cell is missed by all vertical rays. Its wall side is already used, and its opposite vertical side lies between these two old vertices on \(L+1\).

The wall edge from height \(l\) to \(l+1\) is marked by its inner cell. That cell also has its bottom edge used. Its top edge cannot be used, as its clue is at most 2. At \((L,l+1)\) the cycle must therefore continue straight up. The next vertical wall edge is marked by its own inner cell. The gap between these two edges is a singleton at a point with old vertices both above and below. No contact is there, and neither marking clue can be restored by a vertical ray. No reservation can occupy the gap either, since no cell has these two collinear unit edges as sides. This gives an unavailable gap.

The same reasoning applies on the right. The two walls pay with distinct objects. The exterior columns are distinct, the singleton gaps on different vertex lines are distinct, and a clue and a gap are counted separately. The cycle has positive width. This proves (3). Combining (2) and (3) yields
\[
2(w+1)+2\le f+|B_v|+|A_v|+2d_H. \tag{4}
\]
[Wall geometry](SumBound/Walls.lean) · [Two-wall count](SumBound/WallCount.lean)

### 5. Add the orientations

Interchanging the coordinates gives (4) for \(h\), with \(d_V\) counting doubly marked vertical edges. Let \(K=n_1+2n_2\) be the total number of old clue incidences. Each old edge belongs to at most two cells, so \(f+d_H+d_V=K\).

The 1s with a vertical used edge are partitioned into \(A_h\) and \(B_v\) by definition. Those with a horizontal used edge are partitioned into \(A_v\) and \(B_h\). Thus the **four set sizes together sum to \(n_1\)**. Adding (4) to its rotated copy gives
\[
2(w+h)+8\le2(f+d_H+d_V)+n_1=3n_1+4n_2.
\]

Finally, if every clue were a 2, enclose the clues and the proposed cycle in the interior of a much larger rectangle. Traverse consecutive horizontal grid lines back and forth across the clue window, joining successive traversals by unit vertical edges alternately on the right and left, outside the window. Use an even number of traversals so both ends are on the left. Close along a further-left vertical line with a horizontal segment at each end. This is a single simple cycle, and each clued cell sees both horizontal sides and neither vertical side. The closing line can be chosen strictly left of the proposed cycle, giving a different solution. This includes the empty puzzle. Thus \(n_1\ge1\), as required. [Explicit construction](SumBound/Stripes.lean)

## Failed counting arguments

With the original assignments, an outside adjacent-side 2 can cost an extra half incidence in each direction. The singleton at its bend explains how to remove that expense. Counting all horizontal and vertical contacts as though they had distinct starting vertices also fails at convex corners. Equations (2)–(4) use only parallel-ray splices within each orientation. Shared edges and adjacent pairs are combined after those splices have been justified.

## Status of the twelve-clue minimum

The inequalities here establish an upper bound of 8 on the smaller side for eleven or fewer clues. The strip computation for widths 1 to 8 has been completed and excludes every such puzzle, so the minimum is twelve. The optimal general coefficient of \(n\) remains open.
