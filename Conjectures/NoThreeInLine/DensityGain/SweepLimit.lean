import Conjectures.NoThreeInLine.DensityGain.JointScanWeightBound
import Conjectures.NoThreeInLine.DensityGain.SweepApplication

/-! The finite radial process on the grids of side 6k, with the
probability cap and the last extraction written in its own parameters. -/
namespace Wavefront.SweepApplication
open JointScan JointScan.Paper NoThreeInLineWavefront Finset Filter
open scoped Topology

noncomputable def policy (k : ℕ) := criterion (6*k) margin (weight k)
noncomputable def law (k : ℕ) : BoardLaw (6*k) :=
  boardLaw (paperRule (policy k) (weight k)) (radialOrder (6*k))
noncomputable def tree (k : ℕ) :=
  scan (paperRule (policy k) (weight k)) (radialOrder (6*k)) (initial (6*k))

theorem limit_value (k : ℕ) : (policy k).limit = (6*(k:ℝ))^(1-margin) := by
  change (((6*k:ℕ):ℝ)^(1-margin)) = _
  push_cast
  rfl

private theorem pattern_cap : ∀ i j : Fin 6, pattern i j ≤ 31 := by decide

theorem weight_cap (k : ℕ) (z : Point) :
    weight k z ≤ 4/(6*(k:ℝ)) := by
  unfold weight
  split_ifs with h
  · unfold siteMass
    rw [div_mul_eq_div_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply (div_le_iff₀ (by norm_num : (0:ℝ)<10)).2
    have hcap : ((pattern (cell ⟨z.1,h.1⟩) (cell ⟨z.2,h.2⟩)):ℝ) ≤ 31 := by
      exact_mod_cast pattern_cap _ _
    have hs : (0:ℝ) ≤ scale := by norm_num [scale]
    nlinarith [mul_le_mul_of_nonneg_left hcap hs, show scale ≤ 1 by norm_num [scale]]
  · positivity

theorem eventually_half : ∀ᶠ k : ℕ in atTop,
    1 < (policy k).limit ∧ ∀ z ∈ board (6*k),
      0 ≤ weight k z ∧ weight k z*(policy k).limit ≤ 1/2 := by
  have hside : Tendsto (fun k : ℕ => 6*(k:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0:ℝ)<6)
  have htail : Tendsto (fun k : ℕ => 4*(6*(k:ℝ))^(-margin)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (by norm_num [margin] : 0 < margin)).comp hside |>.const_mul 4
  have hK := (tendsto_rpow_atTop (by norm_num [margin] : 0 < 1-margin)).comp hside
  filter_upwards [eventually_gt_atTop 0,htail.eventually_lt_const (by norm_num : (0:ℝ)<1/2),
    (tendsto_atTop.1 hK 2)] with k hk hb htop
  rw [limit_value]
  change (2:ℝ) ≤ (6*(k:ℝ))^(1-margin) at htop
  refine ⟨by linarith, fun z _ => ⟨weight_nonneg k z,?_⟩⟩
  have hp : (0:ℝ) < 6*k := by positivity
  apply (mul_le_mul_of_nonneg_right (weight_cap k z) (Real.rpow_nonneg hp.le _)).trans
  rw [Real.rpow_sub hp,Real.rpow_one,Real.rpow_neg hp.le] at *
  apply le_of_lt (lt_of_eq_of_lt _ hb)
  field_simp

noncomputable def retired (k : ℕ) : ℝ :=
  (tree k).expect (fun o => phaseMass (policy k) (weight k) o .retired)
noncomputable def cancelled (k : ℕ) : ℝ :=
  (tree k).expect (fun o => cancelIndicator (policy k) o.history)

theorem actual_loss : ∀ᶠ k : ℕ in atTop,
    (541*scale/360)*(6*(k:ℝ))-(law k).mean ≤
      retired k + cancelled k*(2*(policy k).limit*((541*scale/360)*(6*(k:ℝ)))) := by
  filter_upwards [eventually_half,eventually_gt_atTop 0] with k hk hk'
  have hsmall : Small (policy k) (weight k) (6*k) :=
    ⟨hk.1,fun v hv => ⟨(hk.2 v hv).1,((hk.2 v hv).2).trans_lt (by norm_num)⟩⟩
  have h := (paper_loss (policy k) (weight k) hsmall).trans
    (add_le_add_right (cancel_expect_le hk.1 hk.2) _)
  rw [board_mass k hk'] at h
  exact h

end Wavefront.SweepApplication
