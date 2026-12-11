import Conjectures.NoThreeInLine.DensityGain.JointScanActualRisk

namespace Wavefront.SweepApplication

open JointScan JointScan.Paper Finset Filter
open scoped Topology

noncomputable def retiredUnit (k : ℕ) (v : Point) (o : State (6*k)) : ℝ :=
  if (ledger (policy k) v o.history).phase = .retired then (ledger (policy k) v o.history).weight else 0

def RiskMoments : Prop :=
  ∀ r : ℕ, 0 < r → ∀ d : ℝ, 0 < d → ∀ᶠ k : ℕ in atTop, ∀ v ∈ board (6*k),
    (tree k).expect (fun o => (ledger (policy k) v o.history).weight * (riskAt v o.history)^r) ≤
      ((1-2*margin)*logSide k)^r + d*(logSide k)^r

private theorem risk_nonneg (v : Point) (past : List Visit) (h : valid past) : 0 ≤ riskAt v past := by
  induction past with
  | nil => exact le_rfl
  | cons e past ih =>
    apply add_nonneg (ih ((valid_cons _ _).mp h).2)
    split
    · exact le_rfl
    · unfold pairRiskCharge;split
      · exact mul_nonneg (h e (List.mem_cons_self ..)).1 (Nat.cast_nonneg _)
      · exact le_rfl

/-- Every fixed-order raw bound (9) is on the real joint law.
The exponent depends only on the requested precision, not on v or k. -/
theorem uniform_retirement_of_risk_moments (hmom : RiskMoments) (e : ℝ) (he : 0 < e) :
    ∀ᶠ k : ℕ in atTop, ∀ v ∈ board (6*k), 0 ≤ (tree k).expect (retiredUnit k v) ∧
      (tree k).expect (retiredUnit k v) < e := by
  classical
  let a := 1-2*margin
  let c := 1-3*margin/2
  have ha : 0 ≤ a := by norm_num [a,margin]
  have hc : 0 < c := by norm_num [c,margin]
  have hac : a < c := by norm_num [a,c,margin]
  have hcb : c < 1-margin := by norm_num [c,margin]
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg ha hc.le) ((div_lt_one hc).mpr hac)
  obtain ⟨r,hr,hre⟩ := ((eventually_gt_atTop 0).and (hpow.eventually_lt_const he)).exists
  rw [div_pow] at hre
  have hgap := (div_lt_iff₀ (pow_pos hc r)).mp hre
  let d := (e*c^r-a^r)/2
  have hd : 0 < d := by dsimp [d];linarith
  filter_upwards [hmom r hr d hd,retirement_threshold_actual,threshold_limit.eventually_const_lt hcb,
      (tendsto_atTop.1 logSide_atTop 1),eventually_half] with k hm hret hth hl hhalf
  have hL : 0 < logSide k := by linarith
  have hsmall : Small (policy k) (weight k) (6*k) :=
    ⟨hhalf.1,fun v hv => ⟨(hhalf.2 v hv).1,((hhalf.2 v hv).2).trans_lt (by norm_num)⟩⟩
  have path (o : State (6*k)) (ho : o ∈ (tree k).support id) :=
    path_of_support (paperRule (policy k) (weight k)) (radialOrder (6*k)) (initial (6*k)) o ho
  intro v hv
  have hM := hm v hv
  have h0 : 0 ≤ (tree k).expect (retiredUnit k v) := by
    rw [← Tree.expect_const (tree k) 0]
    apply expect_le_of_support
    intro o ho
    have hh := (terminal_coherent (policy k) (weight k) hsmall _ o (path o ho)).valid
    unfold retiredUnit;split <;> first | exact Paper.weight_nonneg _ _ _ hh | exact le_rfl
  refine ⟨h0,?_⟩
  have hMk : (tree k).expect (retiredUnit k v) * (c*logSide k)^r ≤
      (tree k).expect (fun o => (ledger (policy k) v o.history).weight * (riskAt v o.history)^r) := by
    rw [←Tree.expect_scale]
    apply expect_le_of_support
    intro o ho
    have hp := path o ho
    have hg := (terminal_coherent (policy k) (weight k) hsmall _ o hp).valid
    have hZ := Paper.weight_nonneg (policy k) v o.history hg
    unfold retiredUnit
    split
    next hh =>
      have hh' := (mul_le_mul_of_nonneg_right hth.le hL.le).trans (hret v hv o hp hh)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hc.le hL.le) hh' r) hZ
    next => simpa only [zero_mul] using mul_nonneg hZ (pow_nonneg (risk_nonneg v _ hg) r)
  have hlarge := hMk.trans hM
  change _ ≤ (a*logSide k)^r+d*(logSide k)^r at hlarge
  rw [mul_pow,mul_pow,←add_mul,←mul_assoc] at hlarge
  have hcancel := (mul_le_mul_iff_left₀ (pow_pos hL r)).mp hlarge
  apply (mul_lt_mul_iff_left₀ (pow_pos hc r)).mp
  dsimp [d] at hcancel
  linarith

theorem retired_sum (k : ℕ) :
    retired k = ∑ v ∈ board (6*k), (tree k).expect (retiredUnit k v) * weight k v := by
  unfold retired phaseMass
  have he (o : State (6*k)) : (∑ v ∈ board (6*k),
      (if (ledger (policy k) v o.history).phase = .retired then
        (ledger (policy k) v o.history).weight * weight k v else 0)) =
      ∑ v ∈ board (6*k), retiredUnit k v o * weight k v := by
    apply sum_congr rfl
    intro v _
    simp [retiredUnit,ite_mul]
  simp_rw [he,Tree.expect_sum,Tree.expect_scale]

theorem retired_tends_zero_of_risk_moments (hmom : RiskMoments) :
    Tendsto (fun k : ℕ => retired k / (6*(k:ℝ))) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro l hl
    filter_upwards [uniform_retirement_of_risk_moments hmom 1 (by norm_num)] with k h
    exact hl.trans_le (div_nonneg (by
      rw [retired_sum]
      exact sum_nonneg fun v hv => mul_nonneg (h v hv).1 (weight_nonneg k v)) (by positivity))
  · intro e he
    filter_upwards [uniform_retirement_of_risk_moments hmom (e/2) (by linarith),
      eventually_gt_atTop 0] with k h hk
    have hs := sum_le_sum (fun v hv => mul_le_mul_of_nonneg_right (h v hv).2.le (weight_nonneg k v))
    rw [←retired_sum,←mul_sum,board_mass k hk] at hs
    apply (div_lt_iff₀ (by positivity : 0<6*(k:ℝ))).mpr
    apply hs.trans_lt
    rw [←mul_assoc]
    apply mul_lt_mul_of_pos_right _ (by positivity)
    norm_num [scale]
    linarith

end Wavefront.SweepApplication
