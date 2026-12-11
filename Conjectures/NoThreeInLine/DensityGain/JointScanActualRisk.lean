import Conjectures.NoThreeInLine.DensityGain.JointScanShortLines
import Conjectures.NoThreeInLine.DensityGain.SweepTails

namespace Wavefront.SweepApplication

open JointScan JointScan.Paper Finset Filter
open scoped Topology

noncomputable def trialCap (k : ℕ) : ℝ := 4*(6*(k:ℝ))^(-margin)
noncomputable def logSide (k : ℕ) : ℝ := Real.log (6*(k:ℝ))
noncomputable def retirementThreshold (k : ℕ) : ℝ :=
  (1-trialCap k)*(1-margin)-58800/logSide k

theorem logSide_atTop : Tendsto logSide atTop atTop :=
  Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0:ℝ)<6))

theorem trialCap_zero : Tendsto trialCap atTop (𝓝 0) := by
  change Tendsto (fun k : ℕ => 4*(6*(k:ℝ))^(-margin)) atTop (𝓝 0)
  have h := (tendsto_rpow_neg_atTop (by norm_num [margin] : 0 < margin)).comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0:ℝ)<6))
  simpa using h.const_mul 4

theorem trialCap_covers (k : ℕ) (hk : 0 < k) (v : Point) :
    weight k v * (policy k).limit ≤ trialCap k := by
  have hp : (0:ℝ) < 6*k := by positivity
  rw [limit_value]
  apply (mul_le_mul_of_nonneg_right (weight_cap k v) (Real.rpow_nonneg hp.le _)).trans_eq
  rw [trialCap,Real.rpow_sub hp,Real.rpow_one,Real.rpow_neg hp.le]
  field_simp

theorem threshold_limit : Tendsto retirementThreshold atTop (𝓝 (1-margin)) := by
  change Tendsto (fun k => (1-trialCap k)*(1-margin)-58800/logSide k) atTop (𝓝 (1-margin))
  have hinv := tendsto_inv_atTop_zero.comp logSide_atTop
  have h1 := ((tendsto_const_nhds (x := (1:ℝ))).sub trialCap_zero).mul_const (1-margin)
  simpa [div_eq_mul_inv,Function.comp_def] using h1.sub (hinv.const_mul 58800)

private theorem actual_params : ∀ᶠ k : ℕ in atTop,
    10 ≤ k ∧ 0 < logSide k ∧ 1/logSide k ≤ 1/200 ∧ 1 < (policy k).limit ∧
      0 ≤ trialCap k ∧ trialCap k ≤ 1/2 ∧ Small (policy k) (weight k) (6*k) := by
  filter_upwards [eventually_half,eventually_ge_atTop 10,(tendsto_atTop.1 logSide_atTop 200),
      trialCap_zero.eventually_le_const (by norm_num : (0:ℝ) < 1/2)] with k hK hk hlog hcap
  refine ⟨hk,by linarith,(div_le_div_of_nonneg_left zero_le_one (by norm_num) hlog),hK.1,
    by unfold trialCap;positivity,hcap,hK.1,fun v hv => ⟨(hK.2 v hv).1,((hK.2 v hv).2).trans_lt (by norm_num)⟩⟩

/-- In the actual pattern the denominator margin can be 1/200 throughout.
Both a height-sensitive budget and a uniform budget are available. -/
theorem eventual_line_budget : ∀ᶠ k : ℕ in atTop, ∀ v ∈ board (6*k), ∀ w ∈ board (6*k),
    v ≠ w → ∀ o : State (6*k), Path (paperRule (policy k) (weight k)) (radialOrder (6*k)) (initial (6*k)) o →
      Mixed.total (Mixed.lineChance v w) o.history ≤
        400*((31/5)/(lineHeight v w:ℝ)+1/logSide k+2*trialCap k) ∧
      Mixed.total (Mixed.lineChance v w) o.history ≤ 1200 := by
  filter_upwards [actual_params] with k hk
  obtain ⟨h10,hlog,hrecip,hK,hcap0,hcap,hsmall⟩ := hk
  intro v hv w hw hn o hpath
  have hk' : 0 < k := by omega
  have hs := all_line_mass k hk' v w hn
  have hu := line_mass_height k hk' v w hv hw hn
  have he : Real.log ((6*k:ℕ):ℝ) = logSide k := by simp [logSide]
  have hC : 0 ≤ lineMass (6*k) (weight k) v w + 1/Real.log ((6*k:ℕ):ℝ) := by
    rw [he]; apply add_nonneg _ (by positivity)
    apply Finset.sum_nonneg;exact fun x _ => weight_nonneg k x
  have hh := line_chance_budget margin (weight k) v w hv hw hn (1/200) (trialCap k)
    (by norm_num) ⟨hcap0,hcap⟩ hC (fun _ => by rw [he];linarith)
    (fun h => by rw [he];linarith [long_line_mass k h10 v w hn h]) hK
    (fun x _ => ⟨weight_nonneg k x,trialCap_covers k hk' x⟩) (radialOrder (6*k))
    (fun x hh => by simpa [board] using (mem_radialOrder _ _).mp hh) o hpath
  rw [he] at hh
  norm_num only at hh
  constructor <;> linarith

/-- Equation (8) on the real radial board scan, with no unspecified
geometric, stochastic or O(1) constants. -/
theorem retirement_threshold_actual : ∀ᶠ k : ℕ in atTop, ∀ v ∈ board (6*k), ∀ o : State (6*k),
    Path (paperRule (policy k) (weight k)) (radialOrder (6*k)) (initial (6*k)) o →
    (ledger (policy k) v o.history).phase = .retired →
      retirementThreshold k * logSide k ≤ riskAt v o.history := by
  filter_upwards [actual_params,eventual_line_budget] with k hp hlines
  obtain ⟨h10,hlog,_,hK,hβ₀,hβ,hsmall⟩ := hp
  have hbd (x : Point) (hx : x ∈ radialOrder (6*k)) : x ∈ board (6*k) := by
    simpa [board] using (mem_radialOrder _ _).mp hx
  intro v hv o hpath hret
  have hb (e : Visit) (he : e ∈ o.history) : e.point ∈ board (6*k) := by
    have h := List.mem_map_of_mem (f:=Visit.point) he
    rw [hpath.history_points] at h
    exact hbd _ (by simpa [initial] using h)
  have hvalid := (terminal_coherent (policy k) (weight k) hsmall _ o hpath).valid
  have hs := short_budget (H:=3) v o.history hb hvalid 1200 (by norm_num)
    (fun w hw hn => (hlines v hv w hw hn o hpath).2)
  norm_num only at hs
  have hr := retired_risk_threshold (policy k) (weight k) v hv (trialCap k) (by linarith) hsmall
    (fun x _ => trialCap_covers k (by omega) x) _ hbd o hpath hret
  change (1-trialCap k)*Real.log (policy k).limit-shortAt 3 v o.history ≤ _ at hr
  rw [limit_value,Real.log_rpow (by positivity : 0 < 6*(k:ℝ))] at hr
  have he : retirementThreshold k*logSide k =
      (1-trialCap k)*((1-margin)*logSide k)-58800 := by
    unfold retirementThreshold
    field_simp
  rw [he]
  change (1-trialCap k)*((1-margin)*logSide k)-shortAt 3 v o.history ≤ _ at hr
  linarith

end Wavefront.SweepApplication
