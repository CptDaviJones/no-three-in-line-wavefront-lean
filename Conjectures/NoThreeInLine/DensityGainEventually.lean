import Mathlib
import Conjectures.NoThreeInLine.DensityGain

/-!
# The density gain for every sufficiently large side

`Conjectures.NoThreeInLine.DensityGain` gives a fixed gain along the sides `6k`.
This file embeds the board of side `6 * (n / 6)` in the board of side `n` and
obtains `(3/2 + 1/10000) * n` points for every sufficiently large `n`.

Nothing in the modules imported here is modified.
-/

namespace Wavefront

/-- A legal configuration stays legal when the containing square is enlarged. -/
theorem Legal.mono {m n : ℕ} {S : Finset (ℕ × ℕ)} (hS : Legal m S) (hmn : m ≤ n) :
    Legal n S :=
  ⟨fun z hz => ⟨lt_of_lt_of_le (hS.1 z hz).1 hmn, lt_of_lt_of_le (hS.1 z hz).2 hmn⟩, hS.2⟩

end Wavefront

open Filter Wavefront Wavefront.SweepApplication
open scoped Topology

/-- Every sufficiently large square grid contains at least `(3/2 + 1/10000) * n`
points with no three collinear. -/
theorem Conjectures.NoThreeInLine.DensityGainEventually :
    ∃ N : ℕ, ∀ n ≥ N, ∃ S : Finset (ℕ × ℕ),
      Legal n S ∧ (3/2 + 1/10000 : ℝ) * n ≤ S.card := by
  let c : ℝ := 3/2 + 1/10000
  have hroom : 0 < 541 * scale / 360 - c := by norm_num [scale, c]
  -- The largest board with the same quotient n / 6 has side 6k + 5.
  have hside : Tendsto (fun k : ℕ => 6 * (k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)
  have hpad : Tendsto (fun k : ℕ => 5 * c / (6 * (k : ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hside
  have hbudget := (expected_loss_vanishes.add hpad).eventually_lt_const
    (show (0 : ℝ) + 0 < 541 * scale / 360 - c by simpa using hroom)
  obtain ⟨K, hK⟩ := eventually_atTop.1 (hbudget.and (eventually_gt_atTop 0))
  refine ⟨6 * K, ?_⟩
  intro n hn
  let k := n / 6
  have hk : K ≤ k := by dsimp [k]; omega
  obtain ⟨hbudget_k, hk_pos⟩ := hK k hk
  have hpos : 0 < 6 * (k : ℝ) := by positivity
  change normalizedLoss k + 5 * c / (6 * (k : ℝ)) < _ at hbudget_k
  rw [normalizedLoss, ← add_div, div_lt_iff₀ hpos] at hbudget_k
  have hmean : c * (6 * (k : ℝ) + 5) < (law k).mean := by
    linear_combination hbudget_k
  obtain ⟨S, hS, hcard⟩ := (law k).witness hmean
  have hlower : 6 * k ≤ n := by dsimp [k]; omega
  have hupper : n ≤ 6 * k + 5 := by dsimp [k]; omega
  have hupper_real : (n : ℝ) ≤ 6 * (k : ℝ) + 5 := by exact_mod_cast hupper
  exact ⟨S, hS.mono hlower, (mul_le_mul_of_nonneg_left hupper_real
    (by norm_num [c] : 0 ≤ c)).trans hcard.le⟩
