import Conjectures.NoThreeInLine.DensityGain.SweepLimit

/-! The two remaining expectations suffice for the actual radial law
on the full sequence of boards of side 6k. -/
namespace Wavefront.SweepApplication
open JointScan JointScan.Paper Finset Filter
open scoped Topology

noncomputable def normalizedLoss (k : ℕ) : ℝ :=
  ((541*scale/360)*(6*(k:ℝ))-(law k).mean)/(6*(k:ℝ))

theorem eventually_loss_nonneg : ∀ᶠ k : ℕ in atTop, 0 ≤ normalizedLoss k := by
  classical
  filter_upwards [eventually_half,eventually_gt_atTop 0] with k hk hk'
  apply div_nonneg _ (by positivity)
  rw [← board_mass k hk']
  let P := policy k
  have hsmall : Small P (weight k) (6*k) :=
    ⟨hk.1,fun v hv => ⟨(hk.2 v hv).1,((hk.2 v hv).2).trans_lt (by norm_num)⟩⟩
  change 0 ≤ _ - (boardLaw (compensatedRule _ _ _) _).mean
  rw [compensated_retirement_loss _ _ _ _ (denominator P _)]
  let T := tree k
  apply le_trans (le_of_eq (Tree.expect_const T 0).symm)
  apply expect_le_of_support
  intro o ho
  have hpath := path_of_support (paperRule P (weight k)) (radialOrder (6*k)) (initial (6*k)) o ho
  have hv := (terminal_coherent P (weight k) hsmall _ o hpath).valid
  apply sum_nonneg
  intro z _
  split_ifs
  · exact le_rfl
  · rw [weight_eq]
    exact mul_nonneg (Paper.weight_nonneg P z _ hv) (weight_nonneg k z)

theorem loss_tends_zero
    (hr : Tendsto (fun k : ℕ => retired k/(6*(k:ℝ))) atTop (𝓝 0))
    (hc : Tendsto (fun k => cancelled k*(policy k).limit) atTop (𝓝 0)) :
    Tendsto normalizedLoss atTop (𝓝 0) := by
  have htop : Tendsto (fun k : ℕ => retired k/(6*(k:ℝ)) +
      (cancelled k*(policy k).limit)*(2*(541*scale/360))) atTop (𝓝 0) := by
    simpa using hr.add (hc.mul_const (2*(541*scale/360)))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop eventually_loss_nonneg
  filter_upwards [actual_loss,eventually_gt_atTop 0] with k h hk
  have hs : (0:ℝ) < 6*k := by positivity
  apply (div_le_div_of_nonneg_right h hs.le).trans_eq
  rw [add_div]
  field_simp

theorem density_of_actual_tails
    (hr : Tendsto (fun k : ℕ => retired k/(6*(k:ℝ))) atTop (𝓝 0))
    (hc : Tendsto (fun k => cancelled k*(policy k).limit) atTop (𝓝 0)) :
    ∃ d : ℝ, 0 < d ∧ ∀ B : ℕ, ∃ n : ℕ, B < n ∧ ∃ S : Finset (ℕ × ℕ),
      Legal n S ∧ (3/2+d)*(n:ℝ) ≤ S.card := by
  refine ⟨margin,by norm_num [margin],?_⟩
  have hsmall := (loss_tends_zero hr hc).eventually_lt_const (by norm_num : (0:ℝ) < 1/10000)
  obtain ⟨K,hK⟩ := eventually_atTop.1 hsmall
  intro B
  let k := max B K + 1
  have hk : 0 < k := Nat.zero_lt_succ _
  have hs : (0:ℝ)<6*k := by positivity
  have hh := (div_lt_iff₀ hs).1 (hK k (by dsimp [k]; omega))
  have hd : (3/2+margin)*(6*(k:ℝ)) < (law k).mean := by
    norm_num [margin,scale] at hh ⊢
    linarith
  obtain ⟨S,hS,hcard⟩ := (law k).witness hd
  exact ⟨6*k,by dsimp [k]; omega,S,hS,by exact_mod_cast hcard.le⟩

end Wavefront.SweepApplication
