import Conjectures.NoThreeInLine.DensityGain.JointScanCancellation
import Conjectures.NoThreeInLine.DensityGain.SweepTails

namespace Wavefront.SweepApplication

open JointScan JointScan.Paper JointScan.Mixed.Groups Finset Filter
open scoped Topology

/-- The probability of actual cancellation, even after multiplication
by the maximum pre-retirement scale, vanishes on the 6k sequence. -/
theorem cancelled_times_limit :
    Tendsto (fun k : ℕ => cancelled k*(policy k).limit) atTop (𝓝 0) := by
  classical
  have ht := cancellation_superpoly (ε := margin) (by norm_num [margin]) (by norm_num [margin]) 2 (by norm_num)
  have hn : Tendsto (fun k : ℕ => 6*(k:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0:ℝ)<6)
  have high := (tendsto_rpow_neg_atTop (by norm_num [margin] : 0 < 1+margin)).comp hn
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds high
  · filter_upwards with k
    apply mul_nonneg
    · exact (tree k).expect_nonneg (fun o => by unfold cancelIndicator; split <;> norm_num)
    · rw [limit_value]; positivity
  · filter_upwards [ht,eventually_gt_atTop 0] with k hk hk0
    have hc := hk (radialOrder (6*k)) (fun x hx => by simpa [board] using (mem_radialOrder _ _).mp hx)
    have hside : 0 < 6*(k:ℝ) := by positivity
    change cancelled k ≤ ((6*k:ℕ):ℝ)^(-(2:ℝ)) at hc
    push_cast at hc
    rw [limit_value]
    apply (mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg hside.le _)).trans_eq
    change (6*(k:ℝ))^(-(2:ℝ))*(6*(k:ℝ))^(1-margin)=(6*(k:ℝ))^(-(1+margin))
    rw [←Real.rpow_add hside]; congr 1; ring

end Wavefront.SweepApplication
