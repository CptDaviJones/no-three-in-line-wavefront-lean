# The four-corner certificate for the angular bound

This note explains how the repository proves

```lean
theorem Wavefront.CornerCover.angular_bound {x y : ℝ}
    (hx : x ∈ Set.Icc 0 1) (hy : y ∈ Set.Icc 0 1) :
    ProfileCap.energy x y ≤ 33/10
```

(`DensityGain/WholeAngular.lean`). The statement is Lemma 5 of T. Prellberg, *A discrete
wavefront construction for the no-three-in-line problem*
([arXiv:2612.12629v1](https://arxiv.org/abs/2612.12629v1)), with the constant 3.28
weakened to 3.30. In the paper the lemma is verified by a C++ program. Here it is a
certificate that the Lean kernel evaluates: 871 boxes with 64,736 slope bins, where the
published program evaluates 60,572 boxes with about 75 million slope bins.

The certificate is small because of one change. The verifiers we have read for this
problem bound a spatial box direction by direction: for each direction they take the
worst point of the box, then square, then sum over the directions. Here the sum over the
directions is formed first, at the four corners of the box, and the worst corner is taken
once, at the end. Sections 3 and 4 say exactly what is computed, Section 5 lists the Lean
theorems that justify it, and Section 8 measures what the change saves.

**How far to trust this note.** Sections 1 to 6 describe Lean code that compiles, and
every claim carries the name of the theorem that states it. The prose was written by an
AI assistant (Claude) from the sources and has not been reviewed by a mathematician.
Where the note and the sources disagree, the sources are right. Sections 7 and 8 report
runs of an ordinary C program. They are measurements, not theorems.

Contents: [1. What is bounded](#1-what-is-bounded) ·
[2. Rays, slope bins, signed jumps](#2-rays-slope-bins-and-signed-jumps) ·
[3. The four-corner bound](#3-the-four-corner-bound) ·
[4. The integer score](#4-the-integer-score-step-by-step) ·
[5. Lean theorems](#5-the-chain-of-lean-theorems) ·
[6. The certificate](#6-the-certificate-and-what-the-kernel-does) ·
[7. Replay without Lean](#7-replaying-the-certificate-without-lean) ·
[8. Measurements](#8-measurements) ·
[9. Using the method elsewhere](#9-using-the-method-elsewhere)

## 1. What is bounded

Let $`h`$ be the symmetric $`6\times 6`$ integer pattern of the paper,

```text
       0 27 28 23 22 19
      27 31 14 12 12 21
h  =  28 14  5  8 10 15
      23 12  8  7  8 12
      22 12 10  8  7 10
      19 21 15 12 10  9
```

and let $`\rho(x,y)=h_{ij}/10`$ for $`i/6\le x<(i+1)/6`$ and $`j/6\le y<(j+1)/6`$. This
is the density on the unit square (`ProfileCap.density`). The sweep of the paper visits
the sites in order of decreasing distance from the corner $`c=(1,1)`$. When it reaches a
point $`p=(x,y)`$, the points already visited are those at least as far from $`c`$ as
$`p`$ is. Write $`V(p)`$ for this set, $`V(p)=\{q:\ \lvert q-c\rvert\ge\lvert p-c\rvert\}`$.

For a slope $`u\in[-1,1]`$ put

```math
P_0(p,u)=\int_{-1}^{1}\rho(q_t)\;\mathbf 1\bigl[\,q_t\in V(p)\,\bigr]\,dt ,\qquad q_t=(x+t,\;y+tu).
```

This is the mass of the already visited part of the line through $`p`$ with slope
$`u`$, measured along the $`x`$-axis (`Slices.field`, `Slices.profile`). Lines closer to
the vertical are treated by exchanging the coordinates: $`P_1(p,u)=P_0(p^{\mathsf T},u)`$
with $`p^{\mathsf T}=(y,x)`$, which is legitimate because $`h`$ is symmetric
(`ProfileCap.axisProfile`). The quantity to bound is

```math
J(p)=\int_{-1}^{1}\bigl(P_0(p,u)^2+P_1(p,u)^2\bigr)\,du
```

(`ProfileCap.energy`, `Angular.angularEnergy`).

The construction works for the density scaled by a factor $`s`$ as long as
$`3s^2J(p)/\pi^2<1-2\varepsilon`$ for every $`p`$ and no line carries mass
$`2-\varepsilon`$ or more. The paper proves
$`J\le J^\ast=12678736196647/3865470566400=3.27999812\ldots`$ and takes
$`s\approx 1.0015`$, which gives the constant $`541\,s/360=1.5050371`$. This development
proves $`J\le 33/10`$ and takes $`s=0.9983`$ and $`\varepsilon=1/10000`$
(`SweepApplication.angular_margin`). The mean density is then
$`541\cdot 0.9983/360=1.50022\ldots`$, and the final theorem states $`1.5001`$.

## 2. Rays, slope bins and signed jumps

This section restates the reduction of Prellberg's Appendix A in the form used by the
Lean code. Nothing in it is new.

**Four charts, two rays.** Write $`u=\pm m`$ with $`0<m<1`$. There are four charts: the
two axes ($`P_0`$ or $`P_1`$) and the two signs of $`u`$. In each chart the line through
$`p`$ consists of two opposite rays. After reflecting the $`x`$-coordinate (flag $`r`$),
the $`y`$-coordinate (flag $`s`$), or both, each ray points in the direction $`(1,m)`$:

```math
P(p,\pm m)=\mathrm{Ray}_{0,\,\sigma}(p,m)+\mathrm{Ray}_{1,\,1-\sigma}(p,m)
```

(`ChordBridge.profile_eq_rays`). The subscripts are the flags $`(r,s)`$, and
$`\sigma=0`$ for the slope $`+m`$, $`\sigma=1`$ for $`-m`$. In a reflected chart the pattern is
$`h'_{ij}=h_{i'j'}`$ with $`i'=5-i`$ if $`r=1`$ and $`j'=5-j`$ if $`s=1`$, and the
corner has coordinates $`(c_r,c_s)`$ with $`c_r=0`$ if $`r=1`$ and $`c_r=1`$ otherwise.

**Integer units.** Lengths are measured in ticks. A cell of the pattern is
$`Q=2^{15}`$ ticks wide and the board $`M=6Q=196608`$ ticks. Heights are the integers
$`h_{ij}=10\rho`$. The root has tick coordinates $`(X,Y)`$ in the chart under
consideration, and the corner is $`(C_r,C_s)=(Mc_r,Mc_s)`$. In these units
$`10\,M\cdot\mathrm{Ray}`$ is the integral of the integer height along the ray with
respect to the abscissa $`\xi`$.

**Where the visited part begins.** The point of the ray at abscissa $`X+t`$ is at least
as far from the corner as the root exactly when

```math
t\ \ge\ E=\frac{2\max\bigl(0,\ (C_r-X)+m\,(C_s-Y)\bigr)}{1+m^2}
```

(`Ray.outside_iff`, `Ray.entry`). The ray first crosses the disc of points not yet
visited and leaves it at $`t=E`$.

**Signed jumps.** Column $`i`$ is the strip $`iQ\le\xi\le R_i`$ with $`R_i=(i+1)Q`$. Let
$`J_0=\lfloor Y/Q\rfloor`$ be the row of the root. Since $`m>0`$ the ray climbs, and it
meets the grid line $`\eta=jQ`$ at the abscissa $`\kappa_j=X+(jQ-Y)/m`$. Inside a column
the height seen by the ray changes only at these crossings. On entering row $`j`$ it
changes by the *jump*

```math
c_{ij}=h'_{ij}-h'_{i,j-1}\quad(J_0<j\le 6,\ \ h'_{i6}=0),\qquad c_{iJ_0}=h'_{iJ_0}.
```

Summation by parts turns the integral over a column into a signed sum of tail lengths.
With $`L_i=\max(iQ,\;X+E)`$ and $`\kappa_{J_0}=-\infty`$,

```math
10\,M\cdot\mathrm{Ray}=\sum_{i=0}^{5}\ \sum_{j=J_0}^{6} c_{ij}\,\tau_i(\kappa_j),\qquad \tau_i(q)=R_i-\min\bigl(R_i,\ \max(L_i,q)\bigr)
```

Here $`\tau_i(q)`$ is the length of the part of column $`i`$ that lies to the right of
$`q`$ and of the start. The jumps have both signs. In Lean,
`RayGeometry.ray_integral_cells` is the sum over the cells, and
`RayGeometry.ray_le_signed` is the signed form, stated as the inequality that is needed.

**Slope bins.** Divide $`[0,1]`$ into $`N`$ equal bins and let
$`a/N\le m\le(a+1)/N`$. Three replacements remove the slope from every quantity.

*The start.* $`X+E\ \ge\ \max(X,\,S)`$, where

```math
S(X,Y)=X+\frac{2N\bigl(N\,(C_r-X)+a_s\,(C_s-Y)\bigr)}{N^2+(a+1)^2}
```

with $`a_s=a`$ if $`s=0`$ and $`a_s=a+1`$ if $`s=1`$
(`CornerGeometry.startAt_le`). Moving the start back to $`\max(X,S)`$ lengthens the
domain of integration. The height is nonnegative, so the integral can only grow, and the
jump formula holds for the lengthened integral with $`L_i=\max(iQ,X,S)`$.

*Crossings at positive jumps.* $`\kappa_j\ \ge\ \kappa^-_j=X+N\,(jQ-Y)/(a+1)`$. An
earlier crossing gives a longer tail, which is the safe direction when $`c_{ij}>0`$.

*Crossings at negative jumps.* $`\kappa_j\ \le\ \kappa^+_j=X+N\,(jQ-Y)/a`$ for
$`a\ge 1`$; for $`a=0`$ the tail is replaced by $`0`$. A later crossing gives a shorter
tail, which is the safe direction when $`c_{ij}<0`$.

Altogether, for every $`m`$ in the bin,

```math
10\,M\cdot\mathrm{Ray}(p,m)\ \le\ \sum_{i=0}^{5}\ \sum_{j=J_0}^{6} c_{ij}\,\max\Bigl(0,\ \min_{k}A^{ij}_k(X,Y)\Bigr)
```

with the four *candidates*

```math
A_0=Q,\qquad A_1=R_i-X,\qquad A_2=R_i-S(X,Y),\qquad A_3=R_i-\kappa^{\mp}_j(X,Y)
```

(`CornerGeometry.ray_width_bound`, `CornerGeometry.widthAt`, `CornerGeometry.branches`).
The last candidate is present only for $`j>J_0`$, with $`\kappa^-_j`$ at a positive jump
and $`\kappa^+_j`$ at a negative one. Everything below rests on one observation:

> For a fixed chart, slope bin, column and row, each candidate is an **affine function
> of the position of the root**.

The slope no longer occurs in the candidates, because it has been replaced by an
endpoint of its bin.

## 3. The four-corner bound

Let $`B=[X_0,X_0+d]\times[Y_0,Y_0+d]`$ be a closed box, in ticks, that lies inside one
cell of the pattern. Its corners are $`p_v`$ for
$`v\in\{\mathrm{ll},\mathrm{lr},\mathrm{ul},\mathrm{ur}\}`$: lower left, lower right,
upper left, upper right.

### 3.1 The usual order

The published algorithm (formalized as `IntegerRay.score`) bounds each term of the
signed sum separately over the box. The start is computed from the corner of the box
that makes it earliest, a positive jump uses the corner that makes its crossing
earliest, a negative jump the corner that makes it latest. This gives one integer
$`\hat z(a)`$ for each chart and bin, with $`10\,M\cdot P(p,u)\le\hat z(a)`$ for all
$`p\in B`$ and all $`u`$ in the bin, and then

```math
100\,M^2N\cdot J(p)\ \le\ \sum_{\text{charts}}\ \sum_{a<N}\ \min\bigl(31M,\ \hat z(a)\bigr)^2\qquad(p\in B)
```

(`AngularDomain.energy_of_score`). The supremum over the box sits inside the sum: it is
taken once for every direction. The verifiers in `agolkjaoi/no-three-in-line-lean` and
`dualverse-ai/no-three-in-line` differ in many details, but they too enclose the chord
mass over the box in each direction bin before squaring.

### 3.2 One set of weights for the whole box

For $`p=(X,Y)\in B`$ let $`\alpha=(X-X_0)/d`$, $`\beta=(Y-Y_0)/d`$ and

```math
w_{\mathrm{ll}}=(1-\alpha)(1-\beta),\qquad w_{\mathrm{lr}}=\alpha(1-\beta),\qquad w_{\mathrm{ul}}=(1-\alpha)\beta,\qquad w_{\mathrm{ur}}=\alpha\beta .
```

The weights are nonnegative, sum to $`1`$, and satisfy
$`\sum_v w_v\,g(p_v)=g(p)`$ for every affine $`g`$ (`Corners.bilinear`). Reflections
and the exchange of the coordinates are affine maps, so the same four weights represent
$`p`$ in all eight ray charts (`CornerCoordinates.mean_coordinates`), and the candidates
of Section 2 commute with them (`CornerGeometry.branch_mean`). The weights depend on
$`p`$. They do not depend on the chart, the direction, the column or the row.

### 3.3 One jump

Fix a chart, a bin and a jump $`(i,j)`$ with value $`c`$. At each corner let
$`\overline A_k(v)\ge A_k(p_v)`$ and $`\underline A_k(v)\le A_k(p_v)`$ be integers
obtained by rounding the divisions outward (`CornerGeometry.start_rounding`,
`CornerGeometry.crossing_rounding`).

*Positive jump.* For any single index $`\kappa`$,

```math
c\,\max\bigl(0,\ \min_kA_k(p)\bigr)\ \le\ c\,\max\Bigl(0,\ \sum_v w_vA_\kappa(p_v)\Bigr)\ \le\ \sum_v w_v\;c\,\max\bigl(0,\ \overline A_\kappa(v)\bigr),
```

by convexity of $`t\mapsto\max(0,t)`$.

*Negative jump.* Now the tail has to be bounded from below:

```math
\max\bigl(0,\ \min_kA_k(p)\bigr)\ \ge\ \min_k\sum_vw_vA_k(p_v)\ \ge\ \sum_v w_v\,\min_k\underline A_k(v),
```

by concavity of the minimum; and the left side is also $`\ge 0`$. Hence
$`c\,\max(0,\min_kA_k(p))\le\sum_vw_v\,c\,\lambda_v`$, where either
$`\lambda_v=\min_k\underline A_k(v)`$ at all four corners or $`\lambda_v=0`$ at all four
corners.

Both cases are `Corners.signed_jump_major`. Two remarks.

- The index $`\kappa`$, and the choice between the two lower proxies, must be the same
  at the four corners. Choosing corner by corner is not sound: if $`A_1`$ takes the
  values $`0`$ and $`10`$ at two corners and $`A_2`$ the values $`10`$ and $`0`$, the
  tail at the midpoint is $`5`$, while the cornerwise minimum is $`0`$ at both. The
  choice may differ from one jump to the next (`CornerScore.jumpVec_eq_vertexJump`).
- Every such choice is sound, and the choice affects only the sharpness of the bound.
  The score takes the $`\kappa`$ with the smallest sum
  $`\sum_v\max(0,\overline A_\kappa(v))`$, and uses the cornerwise minimum when its sum
  over the four corners is positive (`CornerScore.betterUpper`, `CornerScore.takeLower`).

### 3.4 One slope bin

Adding the jump bounds over the rows, the columns and the two rays gives four integers
$`z_v(a)`$, one for each corner, with

```math
0\ \le\ F:=10\,M\cdot P(p,u)\ \le\ \sum_v w_v\,z_v(a)\qquad\text{for all}\ p\in B\ \text{and all}\ u\ \text{in the bin}
```

(`Corners.ray_bound_of_jumps`). By Jensen's inequality for the square,

```math
F^2\ \le\ \Bigl(\sum_vw_vz_v(a)\Bigr)^{2}\ \le\ \sum_v w_v\,z_v(a)^2
```

(`Corners.Blend.jensen_square`). There is a second bound: a chord has mass at most
$`31/10`$, so $`F\le 31M`$ (`ProfileCap.chord_cap`). If
$`\sum_vz_v(a)^2>4\,(31M)^2`$, put $`Z_v(a)=(31M)^2`$ at all four corners; otherwise put
$`Z_v(a)=z_v(a)^2`$. Then $`F^2\le\sum_vw_vZ_v(a)`$ in both cases (`CornerScore.squareVec`, and
`squareVec_major` in `CornerEnergy`). The decision is again common to the four corners.
Taking $`\min(z_v^2,(31M)^2)`$ corner by corner would not be sound.

### 3.5 The angular sum

If $`0\le P\le U_a`$ on the open bin $`a`$ of each chart, then
$`J(p)\le\frac1N\sum_{\text{charts}}\sum_{a<N}U_a^2`$ (`Angular.energy_le_bins`). Let
$`T_v=\sum_{\text{charts}}\sum_{a<N}Z_v(a)`$ be the total at the corner $`v`$. With the
bounds of 3.4,

```math
100\,M^2N\cdot J(p)\ \le\ \sum_{\text{charts}}\ \sum_{a<N}\ \sum_vw_vZ_v(a)\ =\ \sum_v w_v\,T_v\ \le\ \max_v T_v .
```

The two sums can be exchanged only because the weights are the same in every chart and
every bin. The **score** of the box is $`\max_vT_v`$ (`CornerScore.score`), and

```math
\mathrm{score}(B,N)\ \le\ N\cdot\mathrm{peak}\quad\Longrightarrow\quad J(p)\ \le\ \frac{\mathrm{peak}}{100\,M^2}\ \ \text{for every}\ p\in B
```

(`CornerProof.energy_of_corner_score`, for arbitrary `N` and `peak`).

### 3.6 What is gained

With the same integers $`z_v(a)`$ one can also proceed in the usual order:
$`F\le\max_vz_v(a)`$, hence $`100\,M^2N\cdot J\le\sum_a\max_v z_v(a)^2`$. Leaving the cap
aside, the two bounds compare as

```math
\max_v\ \sum_a z_v(a)^2\ \ \le\ \ \sum_a\ \max_v z_v(a)^2 ,
```

with equality only if one corner is the worst in every direction at once. That does not
happen. Moving the root towards one side of the box lengthens the visited part of the
lines in some directions and shortens it in others. The usual order pays, in every bin,
for the variation of that bin's chord over the box. The four-corner order pays for the
variation of the sum, in which those variations largely cancel, and for a Jensen term
$`\sum_vw_vz_v^2-(\sum_vw_vz_v)^2`$, which is of second order in the size of the box.

Section 8.2 measures the effect. With identical corner data and an identical search
rule, changing only the order reduces the number of boxes by a factor of 11 to 16.

The ingredients are standard: evaluating at vertices and using convexity is a classical
device of rigorous numerics, and the signed-jump representation is prior work. To our
knowledge the device has not been applied to this problem before. We checked the
verifiers named in 3.1 and would be glad to be corrected.

## 4. The integer score, step by step

`CornerScore.score B N`, for a box $`B=(X_0,Y_0,d)`$ and $`N`$ slope bins. All
arithmetic is in the integers, and floor and ceiling are the only roundings.

```text
T[v] := 0                                 # the four corners v = ll, lr, ul, ur
for axis in {0, 1}, sign in {-, +}, a in 0 .. N-1:
    z[v] := 0
    for the two rays (r, s) = (0, σ) and (1, 1-σ):         # σ = 1 for the sign -
        # corner v in this chart: exchange the coordinates if axis = 1,
        # then x ↦ M - x if r, and y ↦ M - y if s
        (x[v], y[v]) := corner v in this chart
        J0 := row of the box in this chart
        num[v]  := 2N · ( N·(C_r - x[v]) + a_s·(C_s - y[v]) )
        down[v] := x[v] + floor( num[v] / (N² + (a+1)²) )  # the start S, rounded down
        up[v]   := x[v] + ceil ( num[v] / (N² + (a+1)²) )  # the start S, rounded up
        for i in 0 .. 5, j in J0 .. 6:
            c := h'[i][j] - h'[i][j-1]         # h'[i][J0-1] := 0 and h'[i][6] := 0
            R := (i+1)·Q
            if c > 0:
                candidates:  Q,   R - x[v],   R - down[v],   and for j > J0:
                             R - ( x[v] + floor( N·(jQ - y[v]) / (a+1) ) )
                tail := the candidate with the smallest Σ_v max(0, candidate[v])
                        # the first one on ties
                tail[v] := max(0, tail[v])
            if c < 0:
                tail[v] := min( Q,   R - x[v],   R - up[v],   and for j > J0:
                                R - ( x[v] + ceil( N·(jQ - y[v]) / a ) ) )
                           # for a = 0 the last entry is R - M
                if Σ_v tail[v] ≤ 0:   tail[v] := 0 for all v
            z[v] += c · tail[v]
    if Σ_v z[v]² > 4·(31M)²:   T[v] += (31M)²   for all v
    else:                      T[v] += z[v]²
score := max_v T[v]
```

Here `C_r = 0` if `r`, else `M`; and `a_s = a+1` if `s`, else `a`. The definitions are
`CornerScore.setup`, `crossingVec`, `jumpVec`, `rayVec`, `squareVec`, `totals` and
`score`, in `CornerScore.lean`; `tools/fourcorner.c` is the same computation in C.

## 5. The chain of Lean theorems

All names are in the namespace `Wavefront`.

| step | theorem or definition | module |
|---|---|---|
| a chord is two reflected rays | `ChordBridge.profile_eq_rays` | `ChordBridge` |
| exit from the disc of unvisited points | `Ray.outside_iff`, `Ray.entry` | `WavefrontProgress` |
| the ray integral as a sum over cells | `RayGeometry.ray_integral_cells` | `RayStripGeometry` |
| signed jumps | `RayGeometry.ray_le_signed` | `RayJumpSum` |
| the affine lower start | `CornerGeometry.startAt_le` | `CornerGeometry` |
| a ray is at most the signed sum of four-candidate tails | `CornerGeometry.ray_width_bound` | `CornerGeometry` |
| the candidates commute with the weights | `CornerGeometry.branch_mean` | `CornerAffine` |
| one set of weights for all charts | `CornerCoordinates.mean_coordinates` | `CornerCoordinates` |
| outward rounding at the corners | `CornerGeometry.start_rounding`, `CornerGeometry.crossing_rounding` | `CornerRounding` |
| one jump | `Corners.signed_jump_major` | `CornerInterpolation` |
| the choices made by the score are of the allowed form | `CornerScore.jumpVec_eq_vertexJump` | `CornerChoices` |
| all jumps of a box | `CornerProof.all_jumps` | `CornerProof` |
| one ray | `Corners.ray_bound_of_jumps` | `CornerRayAssembly` |
| one bin: Jensen, or the cap | `Corners.Blend.jensen_square`, `ProfileCap.chord_cap` | `CornerInterpolation`, `ProfileCap` |
| the sum over the bins | `Angular.energy_le_bins`, `Corners.energy_of_corner_scores` | `WavefrontProgress`, `CornerInterpolation` |
| one box | `Corners.energy_of_ray_bounds`, `CornerProof.energy_of_corner_score` | `CornerEnergy`, `CornerProof` |
| the fast evaluation equals the definition | `CornerScore.fastBlock_eq`, `CornerScore.shortBlock_eq` | `FastCornerScore`, `CornerRows` |
| blocks of slope bins | `CornerScore.join_blocks`, `CornerRegions.chunk`, `CornerRegions.stitch`, `CornerRegions.from_blocks` | `CornerBlocks`, `CornerCompact` |
| the tree of boxes | `BoxCover.check_sound`, `BoxCover.check_grow`, `CornerRegions.combine`, `CornerRegions.all_roots` | `BoxCover`, `CornerRootAssembly`, `CornerRegions`, `CornerAllRoots` |
| the unit square | `CornerCover.from_corner`, `CornerCover.whole_square`, `CornerCover.angular_bound` | `CornerCover`, `WholeAngular` |

The soundness of the published bound is formalized as well:
`AngularDomain.energy_of_score` for one box and `AngularDomain.entire_square` for the
paper's constant. What is missing for that route is the evaluation in the kernel, and
Section 8.1 shows why: the published cover has about a thousand times as many slope bins
as the present certificate.

## 6. The certificate and what the kernel does

**Boxes.** A box is a triple `⟨level, ix, iy⟩`: the square of side
$`2^{-\mathrm{level}}/6`$ whose lower left corner is $`(ix,iy)`$ in units of that side
(`BoxCover.Box`). In ticks its side is $`2^{15-\mathrm{level}}`$ (`BoxCover.integerBox`).
The 21 cells $`(i,j)`$ of the pattern with $`i\le j`$ are the roots; the other cells
follow from $`J(x,y)=J(y,x)`$ (`ProfileCap.energy_swap`). A root is either accepted as a
leaf or split into four children, and so on. Children strictly below the diagonal are
skipped. Boxes are closed, so points on shared edges are covered from both sides
(`BoxCover.check`, `BoxCover.check_sound`).

**Leaves.** A leaf is accepted if some number of slope bins works:

```lean
def leaf (b : Box) : Bool :=
  decide (b.level ≤ 11 ∧ ∃ n : Fin 32769, 0 < n.val ∧
    CornerScore.score (integerBox b) n.val ≤ RegionalWideScores.peak * n.val)
```

with `RegionalWideScores.peak = 330 * M^2`. The kernel is never asked to search for `n`.
The certificate names it, and it differs from leaf to leaf: between 2 and 327, with
median 67.

**Blocks.** The angular sum of a leaf is cut into blocks of at most twelve consecutive
slope bins. For each block the certificate states four integers, the contributions of
the block to $`T_{\mathrm{ll}},T_{\mathrm{lr}},T_{\mathrm{ul}},T_{\mathrm{ur}}`$, and the
kernel recomputes them. The whole proof for the cell $`[0,\frac16]^2`$ is

```lean
private theorem b0x0y0 : check leaf 0 ⟨0,0,0⟩ = true :=
  from_blocks _ 3 _ (by decide) (by decide) (by decide)
   (chunk ⟨297470356488,1253326860178,1253326860178,19786202104712⟩ (by decide +kernel))
    (by decide)
```

Three slope bins, one block. The largest of the four totals is
$`19786202104712\le 3\cdot 330\,M^2=38268158607360`$, which gives $`J\le 1.7063`$ on
that cell. A leaf with more bins has several blocks (`CornerRegion03.lean`, 14 bins):

```lean
   (stitch 12 2
   (chunk ⟨64735651287631,128618205406074,85677753354548,169193766614482⟩ (by decide +kernel))
   (chunk ⟨909225657160,6585162863669,825060181497,6408225171951⟩ (by decide +kernel)))
```

- `chunk u (by decide +kernel)` proves `block B N lo len = u`. The kernel reduces the
  left side to four numerals. No compiled code and no `native_decide` is involved. What
  is evaluated is `shortBlock`, a version of `block` that skips the columns and rows in
  which all four tails vanish; `fastBlock_eq` and `shortBlock_eq` prove that the value is
  the same.
- `stitch n m` adds two adjacent blocks (`CornerScore.join_blocks`).
- `from_blocks` checks `level ≤ 11`, `0 < n`, `n < 32769` and, by the last `by decide`,
  that the largest of the four totals is at most `peak * n`.

Stating the four integers is redundant in principle. It splits one long evaluation into
5,807 independent ones of bounded size, and it lets a reader recompute a single block.

**Assembly.** `combine` proves a box from its four children, `check_of_pruning` disposes
of a child below the diagonal, and `check_grow` lets roots that needed different depths
be combined (`CornerRegions.assemble_roots`). The result is

```lean
theorem all_roots : checkRoots leaf 5 = true
```

from which `CornerCover.from_corner` and `CornerCover.whole_square` derive
`angular_bound`.

**Size.**

| quantity | value |
|---|---:|
| root regions, one Lean file each | 21 |
| leaf boxes | 871 |
| leaves at levels 0, 1, 2, 3, 4, 5 | 1, 13, 95, 502, 256, 4 |
| internal boxes; boxes below the diagonal | 292; 26 |
| slope bins, summed over the leaves | 64,736 |
| slope bins of a leaf: fewest, median, most | 2, 67, 327 |
| blocks evaluated by the kernel | 5,807 |
| largest bound certified on a leaf | 3.299996 |

Each slope bin stands for four charts and eight rays. In the build recorded in
[`build-density-gain-eventually.log`](build-density-gain-eventually.log), Lake reports
8,584 s in total for the 21 `CornerRegion` modules, about 0.13 s per slope bin on that
machine; the slowest module, `CornerRegion55`, takes 1,681 s.

![The boxes of the certificate drawn over an estimate of J](four-corner-cover.png)

*Figure.* Colour: an upper estimate of $`J(p)`$ on a grid of $`192\times192`$ points
(the score of a box of one tick with 1024 slope bins, computed by `tools/fourcorner.c`);
values below 2.5 share the darkest colour. Outlines: the 871 leaf boxes of the
certificate, drawn in black or white for contrast. They cover the half $`y\ge x`$; the
other half is the mirror image. The sweep runs towards the upper right corner. Each of
the 260 boxes of levels 4 and 5 contains a grid point with a value above 3.09. The
circle marks the largest value on the grid, 3.254. The figure is an illustration and not
part of the proof.

## 7. Replaying the certificate without Lean

The directory `tools/` contains three small programs. They are not part of the proof.

- `tools/extract_leaves.py` reads the 21 `CornerRegion` files as text and lists every
  leaf with its blocks. Independently of the `combine` lines, it checks that the leaves
  cover all 21 roots.
- `tools/fourcorner.c` is a transcription into C of the computation of Section 4. It
  recomputes the four integers of every block.
- `tools/plot_cover.py` draws the figure of Section 6 from the output of the other two.

```sh
python3 tools/extract_leaves.py Conjectures/NoThreeInLine/DensityGain leaves.txt
cc -O2 -o fourcorner tools/fourcorner.c
./fourcorner replay leaves.txt
```

Output, as recorded in [`four-corner-experiments.log`](four-corner-experiments.log):

```text
files 21  leaves 871  blocks 5807  kernel evaluations 5807  combine nodes 292  boxes below the diagonal 26
roots not covered: none
leaves 871  blocks 5807  slope bins 64736
block entries that differ from the Lean source: 0
leaves whose largest vertex total exceeds 330 M^2 n: 0
largest certified bound: 3.299996286
```

All 23,228 integers agree. The replay adds nothing to the proof, which needs only the
kernel. It shows that Section 4 describes the computation that Lean performs, and it
provides a fast evaluator of the score for the experiments below.

## 8. Measurements

All numbers in this section come from `tools/fourcorner.c`. The complete output is in
[`four-corner-experiments.log`](four-corner-experiments.log). The program can bound a
box in three ways:

- **published**: `IntegerRay.score`, the integer bound of the paper's Appendix A, every
  term at its own worst corner (Section 3.1);
- **bin supremum**: the corner integers $`z_v(a)`$ of this development in the usual
  order, $`\sum_a\max_vz_v(a)^2`$;
- **four-corner**: `CornerScore.score`, $`\max_v\sum_az_v(a)^2`$.

### 8.1 The published program and the certificate

With the published bound and the published rule (a box of level $`k`$ gets
$`16\cdot2^k`$ slope bins and is split if it fails), the program reproduces the output
of the program in the paper's appendix: 60,572 boxes, distributed over the levels as 21,
75, 266, 922, 3261, 10738, 23803, 21317, 169, and the largest accepted value
12678736196647, the numerator of $`J^\ast`$.

| checker | target | boxes evaluated | of these accepted | slope bins evaluated | deepest level |
|---|---:|---:|---:|---:|---:|
| published program | 3.28 | 60,572 | 45,381 | 75,194,160 | 8 |
| published program, weaker target | 3.30 | 34,858 | 26,105 | 29,573,936 | 7 |
| this certificate, in the Lean kernel | 3.30 | 871 | 871 | 64,736 | 5 |

A slope bin is one subinterval of $`[0,1]`$; in every row of the table it serves four
charts. The published program has to evaluate the boxes that it then splits. The kernel
sees only leaves, because the search was done beforehand.

The second row separates the effect of the weaker target: it accounts for a factor of
1.7 in boxes and 2.5 in slope bins. The remaining factors, 40 in boxes and 457 in slope
bins, are due to the certificate.

### 8.2 The three bounds under one search rule

The table above mixes several things: the bound, the freedom to choose the number of
bins for each box, and a search done in advance. To isolate the bound, the same greedy
search was run for all three: try an increasing list of numbers of slope bins up to
$`n_{\max}`$, accept a box at the first number for which it passes, and split it when it
looks hopeless. Only accepted boxes are counted.

| bound | target 3.30: boxes | slope bins | depth | target $`J^\ast`$: boxes | slope bins | depth |
|---|---:|---:|---:|---:|---:|---:|
| published | 27,444 | 4,375,635 | 8 | 52,128 | 10,868,525 | 8 |
| bin supremum | 8,033 | 1,236,925 | 7 | 15,024 | 3,023,636 | 7 |
| four-corner | 679 | 70,881 | 4 | 923 | 125,620 | 5 |

Here $`n_{\max}=512`$. With $`n_{\max}=4096`$ the numbers of boxes are 22,531, 6,812 and
607 for the target 3.30, and 40,569, 11,556 and 826 for $`J^\ast`$.

- From *published* to *bin supremum*, that is, interpolating between the corners
  instead of taking each term at its own worst corner: 3.4 to 3.5 times fewer boxes.
- From *bin supremum* to *four-corner*, that is, the order of supremum and sum and
  nothing else: 11.8 times fewer boxes for the target 3.30 and 16.3 times fewer for
  $`J^\ast`$, and 17.5 and 24.1 times fewer slope bins.

The greedy rule is not optimal for any of the three bounds, and other rules will give
other numbers. The certificate in the repository was found by a different search: it has
871 boxes and 64,736 slope bins, where the greedy rule finds 679 and 70,881.

### 8.3 Sharper targets

The last row of the table in 8.2 says that the paper's own constant is within reach of
the method: a cover for $`J^\ast`$ with 923 boxes and 125,620 slope bins, about twice
the size of the certificate in the repository. The search keeps working below $`J^\ast`$
(four-corner bound, $`n_{\max}=4096`$):

| target | boxes | slope bins | deepest level | slope bins relative to the repository's certificate |
|---|---:|---:|---:|---:|
| $`J^\ast`$ | 826 | 146,641 | 4 | 2.3 |
| 3.27 | 962 | 246,600 | 5 | 3.8 |
| 3.265 | 1,109 | 295,948 | 5 | 4.6 |
| 3.26 | 1,273 | 432,178 | 6 | 6.7 |
| 3.255 | 1,551 | 758,914 | 7 | 11.7 |
| 3.2525 | 1,909 | 1,291,628 | 8 | 20.0 |
| 3.251 | 2,592 | 3,446,144 | 9 | 53.2 |

Evaluating the score on single ticks suggests that the maximum of $`J`$ is close to
3.250 and is attained near $`p=(0.8296,\,0.9630)`$ and its mirror image. The upper
estimates at that point are 3.2543, 3.2509 and 3.2501 for 1024, 4096 and 16384 slope
bins.

What this does and does not mean:

- These covers were found and checked by a C program. None of them has been turned into
  Lean files, and the kernel time has not been measured. If it is proportional to the
  number of slope bins, at the 0.13 s per bin of the recorded build, the covers for
  $`J^\ast`$, 3.26 and 3.255 would take about 5, 16 and 28 hours of processor time,
  against 2.4 hours for the present certificate.
- The criterion of Section 1 is $`3s^2J/\pi^2<1-2\varepsilon`$. If a bound
  $`J\le J_0`$ were formalized, and if the rest of the argument carried over with a
  scale $`s`$ just below $`\pi/\sqrt{3J_0}`$, the same $`6\times6`$ pattern would give
  the constant $`541\pi/(360\sqrt{3J_0})`$: 1.5050 for $`J^\ast`$, 1.5096 for 3.26 and
  1.5108 for 3.255. This is arithmetic with the formula of the paper. It is not a
  result. We have not asked the author whether the threshold 3.28 was chosen for a
  reason that this reading misses.

## 9. Using the method elsewhere

**A sharper target for the same pattern.** `CornerProof.energy_of_corner_score` holds
for every `peak`, so only data has to change: the `leaf` predicate (for $`J^\ast`$ the
constant already exists as `RegionalScores.peak`), the 21 certificate files, and the
numeral in `CornerCover.from_corner`. The command
`fourcorner search TARGET NMAX corner OUT` writes a cover as lines `level ix iy n`.
Generating the Lean files from such a list is mechanical, in the format shown in
Section 6, but no generator is included.

Downstream, the constant `33/10` occurs literally in six modules (`CornerCover`,
`WholeAngular`, `JointScanBaseline`, `ActualPairRisk`, `RiskMomentAssembly`,
`SweepApplication`), together with `scale = 9983/10000` and `margin = 1/10000`.
`WavefrontProgress` already contains the arithmetic for the paper's constants
(`scale_admissible`, `mass_margin`), and `GridLines.determinant_line_capacity` is proved
for every scale up to `501/500`, which covers the paper's scale but not the larger
scales that targets below $`J^\ast`$ would allow. Whether the assembly goes through
after the numerals are changed has not been tried.

**Another density.** The certificate layer uses three properties of the density.

1. It is nonnegative and constant on the cells of a grid, and every box lies inside one
   cell. This makes the candidates affine on the box. Nonnegativity is what allows the
   start to be moved back (Section 2).
2. The sweep goes by distance from a corner, so the visited part of a ray begins where
   the ray leaves a disc, and this start has the affine lower bound $`S`$. Another
   order needs another start.
3. The pattern is symmetric. This is used twice: to treat the second axis by exchanging
   the coordinates, and to restrict the roots to $`i\le j`$.

Specific to the $`6\times6`$ pattern are the table `IntegerRay.cellHeight`, the loops
over 6 columns and 7 rows, the cap 31, the constants `Q` and `M`, and the 21 roots. The
interpolation lemmas in `CornerInterpolation` do not mention the pattern.

**Possible refinements**, none of them tried.

- A search that chooses the numbers of slope bins and the subdivision so as to minimise
  the total number of slope bins, in place of the greedy rule.
- The last step, $`\sum_vw_vT_v\le\max_vT_v`$, is the only place where a term of first
  order in the size of the box is lost. A bound that uses the totals at the corners of
  neighbouring boxes might reduce it.

## Provenance

The Lean proof was generated by `gpt-6.2-astra` with the Codex harness (see the README).
This note, the programs in `tools/` and the figure were written with Claude on
2026-12-11, from the Lean sources of this repository and from runs of those programs.
No human has checked the note line by line.
