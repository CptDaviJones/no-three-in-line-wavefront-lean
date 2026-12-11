import Conjectures.NoThreeInLine.DensityGain.JointScanRetirement
import Conjectures.NoThreeInLine.DensityGain.ProfileCap

/-! Constants and extraction for the weaker uniform angular target 33/10.
The weights are sampled at the sites of the same legal board law. -/
namespace Wavefront.SweepApplication
open JointScan NoThreeInLineWavefront Finset Filter
open scoped Topology

noncomputable def scale : ℝ := 9983/10000
noncomputable def margin : ℝ := 1/10000

theorem angular_margin : 3*scale^2*(33/10)/Real.pi^2 < 1-2*margin := by
  apply (div_lt_iff₀ (sq_pos_of_pos Real.pi_pos)).2
  have hp : (3.14159:ℝ) < Real.pi := lt_trans (by norm_num) Real.pi_gt_d20
  calc
    3*scale^2*(33/10) < (1-2*margin)*(3.14159:ℝ)^2 := by norm_num [scale,margin]
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hp.le 2) (by norm_num [margin])

noncomputable def weight (k : ℕ) (z : Point) : ℝ :=
  if h : z.1 < 6*k ∧ z.2 < 6*k then
    siteMass scale k ⟨z.1,h.1⟩ ⟨z.2,h.2⟩ else 0

theorem weight_nonneg (k : ℕ) (z : Point) : 0 ≤ weight k z := by
  unfold weight
  split_ifs <;> first | exact le_rfl | unfold siteMass scale; positivity

theorem board_mass (k : ℕ) (hk : 0 < k) :
    (∑ z ∈ board (6*k), weight k z) = (541*scale/360)*(6*(k:ℝ)) := by
  rw [← total_mass _ _ hk,board,sum_product]
  rw [← Fin.sum_univ_eq_sum_range (fun i => ∑ j ∈ range (6*k), weight k (i,j)) (6*k)]
  apply sum_congr rfl
  intro i _
  rw [← Fin.sum_univ_eq_sum_range (fun j => weight k (i.val,j)) (6*k)]
  apply sum_congr rfl
  intro j _
  simp [weight,i.isLt,j.isLt]

/-- A uniform relative loss tending to zero, for these actual laws and
weights, gives the fixed density excess 1/10000. -/
theorem density_of_relative_loss (law : (k : ℕ) → BoardLaw (6*k)) (loss : ℕ → ℝ)
    (hlim : Tendsto loss atTop (𝓝 0)) (hm : ∀ᶠ k in atTop, ∀ z ∈ board (6*k),
      (1-loss k)*weight k z ≤ marginal (law k) z) :
    ∀ B : ℕ, ∃ n : ℕ, B < n ∧ ∃ S : Finset (ℕ × ℕ),
      Legal n S ∧ (3/2+margin)*(n:ℝ) ≤ S.card := by
  have hsmall : ∀ᶠ k in atTop, loss k < (1/20000:ℝ) :=
    hlim.eventually (gt_mem_nhds (by norm_num))
  obtain ⟨K,hK⟩ := eventually_atTop.1 (hsmall.and hm)
  intro B
  let k := max B K + 1
  have hk : 0 < k := Nat.zero_lt_succ _
  have hlarge : K ≤ k := by dsimp [k]; omega
  obtain ⟨hh,hpoint⟩ := hK k hlarge
  have hmean := sum_le_sum hpoint
  rw [← mul_sum,board_mass k hk,sum_marginals] at hmean
  have hside : 0 < 6*(k:ℝ) := by positivity
  have hex : (3/2+margin)*(6*(k:ℝ)) < (law k).mean := by
    apply lt_of_lt_of_le _ hmean
    rw [← mul_assoc (1-loss k)]
    apply mul_lt_mul_of_pos_right _ hside
    norm_num [margin,scale] at *
    linarith
  obtain ⟨S,hS,hs⟩ := (law k).witness hex
  exact ⟨6*k,by dsimp [k]; omega,S,hS,by exact_mod_cast hs.le⟩

end Wavefront.SweepApplication
