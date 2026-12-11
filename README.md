# A Lean 4 proof that the no-three-in-line bound 3/2 can be beaten

For every sufficiently large `n`, the `n × n` integer grid contains at least
`(3/2 + 1/10000)·n` points with no three collinear. The proof uses Lean 4 with Mathlib.

The proof formalizes the wavefront construction of Thomas Prellberg
([arXiv:2612.12629v1](https://arxiv.org/abs/2612.12629v1)) for a slightly weakened set of
constants, and replaces the paper's C++ verification by a certificate that is evaluated
inside the Lean kernel.

> **Status.** The goldbach.tech CI checked the original theorem for arbitrarily large
> sides, and the project merged it on 2026-12-10. This release adds the all-sides
> corollary below, in a separate file that the CI has not seen.
> See [Verification status](#verification-status).

## The theorem

```lean
theorem Conjectures.NoThreeInLine.DensityGain :
    (let valid := fun (n : ℕ) (S : Finset (ℕ × ℕ)) =>
        (∀ z ∈ S, z.1 < n ∧ z.2 < n) ∧
        (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → a ≠ c → b ≠ c →
          ((b.1 : ℤ) - (a.1 : ℤ)) * ((c.2 : ℤ) - (a.2 : ℤ)) ≠
          ((b.2 : ℤ) - (a.2 : ℤ)) * ((c.1 : ℤ) - (a.1 : ℤ)));
     ∃ d : ℝ, 0 < d ∧ ∀ B : ℕ, ∃ n : ℕ, B < n ∧
       ∃ S : Finset (ℕ × ℕ), valid n S ∧ (3/2 + d) * (n : ℝ) ≤ (S.card : ℝ))
```

The original statement above spells out grid membership and noncollinearity.
The stronger theorem uses `Wavefront.Legal` for those same two conditions. It lives in
its own file, `Conjectures/NoThreeInLine/DensityGainEventually.lean`, so that the 120
CI-checked files stay byte-for-byte as they were merged.

```lean
theorem Conjectures.NoThreeInLine.DensityGainEventually :
    ∃ N : ℕ, ∀ n ≥ N, ∃ S : Finset (ℕ × ℕ),
      Wavefront.Legal n S ∧ (3/2 + 1/10000 : ℝ) * n ≤ S.card
```

For a grid of side `n`, take `k = n / 6` rounded down. On the grid of side `6k`,
the mean cardinality per unit side tends to `541 · 0.9983 / 360 = 1.5002230555…`.
Its strict surplus over `1.5001` absorbs the at most five extra rows and columns:
eventually some legal set has at least `1.5001 · (6k + 5)` points.
`Wavefront.Legal.mono` places the same set in the grid of side `n`.
In particular, if `D(n)` is the maximum size of a legal set, then `liminf D(n)/n ≥ 1.5001`.

## Credits and prior work

Nothing in the mathematical strategy is new. It is due to:

- **T. Prellberg**, *A discrete wavefront construction for the no-three-in-line problem*,
  arXiv:2612.12629v1 (7 Dec 2026): the `6 × 6` integer pattern, the one-trial-per-site
  compensated sweep, the two-inequality criterion (his Theorem 2), Lemmas 3–5 and the
  integer verification algorithm of his Appendix A.
- The sources Prellberg builds on: the 481-phase manuscript in
  `agolkjaoi/no-three-in-line-lean` (signed corner representation of chords, compensation
  on short lines, mixed moments) and the quadratic wavefront of `radon_spectrist`
  (rStation papers 133 and 135).
- **Hall, Jackson, Sudbery, Wild** (1975) for the classical `(3/2 − o(1))·n` bound.

## What this development adds

### 1. A four-corner certificate for the angular bound

The quantity to bound is, for every point `p` of the unit square, an "angular energy":
the integral over directions of the squared chord mass through `p`. All published
verifiers for this problem that we have read (Prellberg; agolkjaoi; DualverseAI) cover the
square by boxes and proceed in the order

    for each direction bin:  take the supremum of the chord mass over the box,
    then square, then sum over bins.

Here the order is reversed. Every point of a box is written as a convex combination of
the four corners, **with one set of weights shared by all directions**. Each chord mass is
bounded by the same convex combination of four integer corner values. Convexity of the
square (Jensen) then moves the square inside the average, so that

    energy(p)  ≤  max over the four corners of  Σ_bins (corner value)².

The supremum over the box is taken once, after the angular sum, instead of once per
direction. To our knowledge this is the first use of this device for this problem; the
ingredients (signed corner jumps, box subdivision, outward integer rounding) are not new.

| checker | target | boxes evaluated | slope bins evaluated | max depth |
|---|---:|---:|---:|---:|
| Prellberg's C++ program | 3.28 | 60,572 | 75,194,160 | 8 |
| the same program with the weaker target | 3.30 | 34,858 | 29,573,936 | 7 |
| this certificate, in the Lean kernel | 3.30 | 871 | 64,736 | 5 |

A slope bin is one subinterval of `[0,1]`; in every row it serves four direction charts.
The weaker target accounts for a factor of 1.7 in boxes and 2.5 in slope bins. To isolate
the reversal of the order, one search rule was run on identical corner data in both
orders: the reversal alone gives 12 to 16 times fewer boxes (679 against 8,033 for the
target 3.30, and 923 against 15,024 for Prellberg's constant).

[`docs/four-corner-certificate.md`](docs/four-corner-certificate.md) is a technical note
on the certificate: the mathematics, the exact integer algorithm, the Lean theorems that
justify it, and these measurements. `tools/` holds a stand-alone C evaluator of the same
score; it reproduces all 5,807 block values of the certificate outside Lean.

Relevant modules: `CornerInterpolation`, `CornerEnergy` (`squareVec_major`,
`energy_of_ray_bounds`), `CornerCoordinates`, `CornerScore`, `CornerProof`.

### 2. A certificate format the kernel can evaluate

- Each leaf box chooses its own number of slope bins (from 2 to 327).
- The angular sum of a box is split into contiguous blocks; the certificate stores four
  integers per block and the kernel recomputes each block (`decide +kernel`). There are
  5,807 such blocks. No `native_decide` is used.
- Rows and columns whose four corner tails vanish are skipped, with a soundness proof.
- The 21 root regions (cells `i ≤ j` of the `6 × 6` pattern) are subdivided independently
  and assembled bottom-up.

Modules: `BoxCover`, `CornerBlocks`, `CornerCompact`, `FastCornerScore`, `CornerRows`,
`CornerRootAssembly`, `CornerRegion00` … `CornerRegion55`, `WholeAngular`.

### 3. A complete formalization of the probabilistic argument

- The history-dependent random sweep is modelled as a finite binary tree of trial
  outcomes. No measure theory is used.
- Exact identity for the expected shortfall: it equals the expected frozen weight at the
  skipped sites (`compensated_retirement_loss`, `paper_loss`).
- Prellberg's Lemma 3 (mixed moments) and Lemma 4 (cancellation probability), the latter
  uniformly in the sweep order.
- Soundness of the integer ray algorithm with respect to the real integrals (floors,
  ceilings, clipping).
- Uniform comparison between lattice pair sums and the continuum angular integral.
- Line capacity `< 1.99` for every line through two grid points, via integer determinants.
- Boundary cases: ties in the radial order, repeated sites, zero masses, shared lines,
  points on the diagonal and on shared box boundaries, sites after an early stop.

## Differences from the paper

| | Prellberg | this development |
|---|---|---|
| angular bound | `J(p) ≤ 3.28` | `energy ≤ 33/10` |
| density scale | `≈ 1.0015` | `9983/10000` |
| retirement exponent `ε` | any small `ε` | `1/10000` |
| grid sides | all sufficiently large `n` | all sufficiently large `n`, using the sweep on `6⌊n/6⌋` |
| constant | `1.5050371` | `1.5001` |

## Layout

| layer | modules | paper |
|---|---|---|
| foundations | `WavefrontProgress` | §1, §4 |
| sweep process | `JointScan`, `JointScanStopping`, `JointScanRetirement`, `JointScanPaper`, `JointScanTests` | §2 |
| probability estimates | remaining `JointScan*`, `Pencil*`, `Pair*`, `Exceptional*`, `SplitMomentSum` | §3 |
| angular certificate | `Ray*`, `IntegerRay`, `RoundRay`, `JumpScale`, `Corner*`, `BoxCover`, `CornerRegion*` | §5, App. A |
| assembly | `Grid*`, `ActualPairRisk`, `RiskMomentAssembly`, `Sweep*`, `FullDensityGain` | Thm 1, Thm 2 |

120 Lean files (28,788 lines, 1,897 theorems) form the CI-checked proof; every one of
them is in the import closure of `DensityGain`. One further file,
`DensityGainEventually.lean` (about 55 lines), holds `Legal.mono` and the corollary.
The only external import is `Mathlib`.

Outside the proof, and not used by Lean: the technical note
`docs/four-corner-certificate.md` with its figure and `docs/four-corner-experiments.log`,
and `tools/` (`fourcorner.c`, `extract_leaves.py`, `plot_cover.py`), which replay the
angular certificate, search for covers and draw the figure.

## Building

Requires [elan](https://github.com/leanprover/elan). The toolchain (Lean v4.36.0) and the
Mathlib commit are pinned.

```sh
lake exe cache get
lake build Conjectures.NoThreeInLine.DensityGainEventually
```

The [build log](docs/build-density-gain-eventually.log) records a successful local build
with Lean 4.36.0 on Windows. Lake compiled all 121 project modules from source and reused
the cached dependencies at the revisions in `lake-manifest.json`.

## Verification status

Done:

- Accepted by the goldbach.tech CI as lemma `L-no-three-in-line-density-gain`
  (run `1796917152156244`), merged as commit `3f9c8ad` of
  `CGandGameEngineLearner/goldbach-proofs`, path `lean/Conjectures/NoThreeInLine/`.
- The merge is [pull request #9713](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/9713)
  of that repository. The 120 files `DensityGain.lean` and `DensityGain/*.lean` here are
  byte-identical to the submitted sources. `SHA256SUMS.txt` lists all hashes relative to
  `Conjectures/NoThreeInLine/`; the hash of `DensityGain.lean` equals the one in the
  platform's evidence record (`2da445ba…d33b`).
- On 2026-12-11, `lake build Conjectures.NoThreeInLine.DensityGainEventually` succeeded
  with the corollary in its own module. Separate `#print axioms` runs for `DensityGain`
  and `DensityGainEventually` each reported `[propext, Classical.choice, Quot.sound]`.
  The [axiom log](docs/print-axioms.log) includes both inputs, outputs and exit codes.
- Text scan of all 121 files: no `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`,
  `implemented_by`, `opaque`.
- A separate C program (`tools/fourcorner.c`) recomputed the 5,807 blocks of the angular
  certificate and found the same 23,228 integers as the Lean sources
  ([log](docs/four-corner-experiments.log)). This checks the description of the
  certificate; the proof itself needs only the kernel.

Open (help welcome):

- [ ] Independent rebuild on a second machine.
- [ ] Review by someone other than the submitter.

## Known issues

- The header comment of `DensityGain/WavefrontProgress.lean` is an early progress note. It
  mentions a gain of `1/200` and says some estimates remain to be done. Both remarks are
  out of date; the file is left unchanged here to keep it identical to the checked source.

## Possible next steps

For anyone, human or AI, who wants to continue:

1. Formalize a sharper angular bound, to recover `1.5050371` in Lean. Run outside Lean,
   the same score covers the board for Prellberg's constant `3.27999…` with 923 boxes and
   125,620 slope bins, about twice the size of the certificate here, and for targets down
   to `3.251` with more work (Section 8.3 of the technical note). Nobody has yet turned
   such a cover into Lean files or adapted the constants of the assembly.
2. Apply it to stronger densities, such as the `20 × 20` table of DualverseAI
   (claimed `1.53002475`). This needs the pattern-specific lemmas (total mass, line
   capacity, grid side) generalized beyond the `6 × 6` pattern.

## AI disclosure

The Lean proof was generated by `gpt-6.2-astra` with the Codex harness, directed and
submitted by GitHub `@cptdavijones`. This README, the technical note in `docs/` and the
programs in `tools/` were written with Claude.
A human has not read every proof line by line; correctness rests on the Lean kernel.

## License

Apache-2.0, as in the repository the proof was merged into. See `LICENSE`.
