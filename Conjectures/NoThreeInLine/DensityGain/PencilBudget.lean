import Conjectures.NoThreeInLine.DensityGain.PencilPrices
import Conjectures.NoThreeInLine.DensityGain.PencilDecay

namespace Wavefront.JointScan.Mixed.Groups
open Finset Paper.Pencils

noncomputable def extensionBudget (K : ℕ) (β : ℝ) (n : ℕ) : ℝ :=
  ((K:ℝ)+7)^2 * (β*K + (31/10)*overlapConstant (2*K)*(n:ℝ)^(-(1/10:ℝ)))

theorem extension_cost_power {k : ℕ} (hk : 0 < k) (u w : Point) (hu : u ∈ board (6*k))
    (hw : w ∈ board (6*k)) (β : ℝ) (hβ : 0 ≤ β) (K : ℕ) (old : Finset Point)
    (hK : old.card ≤ K) :
    ∑ g ∈ atoms (6*k) 3 u w, extension (cap β) (SweepApplication.weight k) old (labels g) ≤
      extensionBudget K β (6*k) := by
  have hr : (old.card:ℝ) ≤ K := by exact_mod_cast hK
  have hdirs (p : Point) : (oldDirs p old).card ≤ 2*K := (oldDirs_card p old).trans (by omega)
  have h := overlap_power (6*k) (2*K) (by omega) u w hu hw _ _ (hdirs u) (hdirs w)
  push_cast at h ⊢
  let Z := ∑ i ∈ Paper.Pencils.offLine (6*k) u w,
    charge (oldDirs u old) u i * charge (oldDirs w old) w i
  have hz : 0 ≤ Z := sum_nonneg (fun i _ =>
    mul_nonneg (charge_bounds (oldDirs u old) u i).1 (charge_bounds (oldDirs w old) w i).1)
  have hp : (31/10)/(6*(k:ℝ))*Z ≤ (31/10)*overlapConstant (2*K)*(6*(k:ℝ))^(-(1/10:ℝ)) := by
    change Z/(6*(k:ℝ)) ≤ _ at h
    calc
      _ = (31/10)*(Z/(6*(k:ℝ))) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ)≤31/10)).trans_eq (by ring)
  apply (extension_cost hk u w hu hw β hβ old).trans
  change ((old.card:ℝ)+7)^2 * (β*old.card + (31/10)/(6*(k:ℝ))*Z) ≤ _
  unfold extensionBudget
  push_cast
  apply mul_le_mul
  · exact pow_le_pow_left₀ (by positivity) (by linarith) _
  · exact add_le_add (mul_le_mul_of_nonneg_left hr hβ) hp
  · positivity
  · positivity

end Wavefront.JointScan.Mixed.Groups
