import Conjectures.NoThreeInLine.DensityGain.ActualPairRisk
import Conjectures.NoThreeInLine.DensityGain.PairWords
import Conjectures.NoThreeInLine.DensityGain.ExceptionalExtensions
import Conjectures.NoThreeInLine.DensityGain.JointScanRetirementTail

/-! Closing the fixed-order retirement moment from a mixed-moment
estimate for complete words and the actual directional certificate. -/
namespace Wavefront.RiskMomentAssembly
open JointScan JointScan.Paper JointScan.Mixed.Groups SweepApplication ProfileCap
  PairWords ExceptionalPairMass SplitMomentSum Finset Filter
open scoped Classical Topology

noncomputable def pairs (k : ℕ) (v : Point) := priorPairs (radialOrder (6*k)) v
noncomputable def saved (k : ℕ) (v : Point) (o : State (6*k)) := (ledger (policy k) v o.history).weight
noncomputable def rate : ℝ := 1-2*margin

theorem rate_pos : 0 < rate := by norm_num [rate,margin]

def Baseline : Prop := ∀ r : ℕ, 0 < r → ∀ η : ℝ, 0 < η →
  ∃ (D : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ᶠ k : ℕ in atTop, ∀ v ∈ board (6*k),
    ∀ l : List Pair, admissible (pairs k v) l → l.length = r →
      (tree k).expect (fun o => saved k v o * payoff (randomTerm k) l o) ≤
        price (fee k) l * (if dirty (flag v D) l then C else (1+η))

private theorem risk_expansion {k : ℕ} (hsmall : Small (policy k) (weight k) (6*k))
    (v : Point) (o : State (6*k)) (ho : o ∈ (tree k).support id) :
    riskAt v o.history = ∑ q ∈ pairs k v, randomTerm k q o := by
  have h := path_of_support (paperRule (policy k) (weight k)) (radialOrder (6*k)) (initial (6*k)) o ho
  have he := (terminal_coherent (policy k) (weight k) hsmall _ o h).selected_eq
  rw [risk_on_path _ v _ (radialOrder_nodup _) o h,he]
  rfl

private theorem regular_sum (k : ℕ) (v : Point) (D : ℕ) (l : List Pair) :
    (∑ q ∈ (pairs k v).filter (fun q => ¬flag v D l q), fee k l q) ≤
      ∑ q ∈ pairs k v, weight k q.1*weight k q.2 := by
  calc
    _ = ∑ q ∈ (pairs k v).filter (fun q => ¬flag v D l q), weight k q.1*weight k q.2 := by
      apply sum_congr rfl
      intro q hq
      have h := (mem_filter.mp hq).2
      have h₁ : q.1 ∉ seen l := fun he => h (Or.inl (Or.inl he))
      have h₂ : q.2 ∉ seen l := fun he => h (Or.inr (Or.inl he))
      simp [fee,cost,h₁,h₂]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun q _ _ =>
      mul_nonneg (weight_nonneg k q.1) (weight_nonneg k q.2))

private theorem total_prior {k : ℕ} {v : Point} (hv : v ∈ board (6*k)) (h : ∀ p l t,
    radialOrder (6*k) = l++p::t → PairFamilyBound.pairMass p (weight k) l ≤ rate*logSide k) :
    (∑ q ∈ pairs k v, weight k q.1*weight k q.2) ≤ rate*logSide k := by
  obtain ⟨l,t,he⟩ := List.append_of_mem ((mem_radialOrder (6*k) v).2 (by simpa [board] using hv))
  have hh := h v l t he
  have hn := radialOrder_nodup (6*k)
  rw [he] at hn
  simpa only [pairs,he,prior_mass_eq hn] using hh

private theorem budget_mono (D : ℕ) {a b : ℕ} (h : a ≤ b) :
    exceptionalBudget a D ≤ exceptionalBudget b D := by
  unfold exceptionalBudget
  gcongr

private theorem bad_sum {k : ℕ} (hk : 0 < k) (v : Point) (hv : v ∈ board (6*k))
    (D r : ℕ) (l : List Pair) (hl : admissible (pairs k v) l) (hlen : l.length ≤ r) :
    (∑ q ∈ (pairs k v).filter (flag v D l), fee k l q) ≤ exceptionalBudget (2*r) D := by
  have hs : seen l ⊆ board (6*k) := seen_subset l (fun q h =>
    ⟨(admissible_prior v (hl q h)).board_left,(admissible_prior v (hl q h)).board_right⟩)
  have h := exceptional_extension hk v hv (seen l) hs D (pairs k v) (fun q h => by
    have a := admissible_prior v h
    exact ⟨a.board_left,a.board_right,a.root_left,a.root_right,a.line⟩)
  apply le_trans _ (h.trans (budget_mono D ((seen_card l).trans (Nat.mul_le_mul_left 2 hlen))))
  apply le_of_eq (sum_congr _ (fun _ _ => rfl))
  ext q
  simp [flag]

private theorem finite_moment {k : ℕ} (hk : 0 < k) (v : Point) (hv : v ∈ board (6*k))
    (hsmall : Small (policy k) (weight k) (6*k)) (D r : ℕ) (η C R : ℝ)
    (hη : 0 < η) (hC : 0 ≤ C) (hR : 0 ≤ R)
    (hprior : (∑ q ∈ pairs k v, weight k q.1*weight k q.2) ≤ R)
    (base : ∀ l : List Pair, admissible (pairs k v) l → l.length = r →
      (tree k).expect (fun o => saved k v o * payoff (randomTerm k) l o) ≤
        price (fee k) l * (if dirty (flag v D) l then C else (1+η))) :
    (tree k).expect (fun o => saved k v o*(riskAt v o.history)^r) ≤
      (1+η)*R^r+C*((R+exceptionalBudget (2*r) D)^r-R^r) := by
  have h := moment (tree k) (pairs k v) (randomTerm k) (saved k v) (fee k) (flag v D) r
    (1+η) C R (exceptionalBudget (2*r) D) (by linarith) hC hR (by unfold exceptionalBudget; positivity)
    (fun l q => mul_nonneg (cost_nonneg k _ _) (cost_nonneg k _ _)) base
    (fun l _ _ => (regular_sum k v D l).trans hprior)
    (fun l hl hh => bad_sum hk v hv D r l hl hh.le)
  apply le_trans _ h
  apply expect_le_of_support
  intro o ho
  exact le_of_eq (by rw [risk_expansion hsmall v o ho])

theorem risk_moments (certificate : ∀ x ∈ Set.Icc (0:ℝ) 1,
    ∀ y ∈ Set.Icc (0:ℝ) 1, energy x y ≤ 33/10) (baseline : Baseline) : RiskMoments := by
  intro r hr d hd
  let η := d/(2*(rate^r+1))
  have hc := rate_pos
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨D,C,hC,hbase⟩ := baseline r hr η hη
  let B := exceptionalBudget (2*r) D
  have h0 : Tendsto (fun k : ℕ => B/logSide k) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp logSide_atTop).const_mul B
  have hlim : Tendsto (fun k : ℕ => (1+η)*rate^r+C*((rate+B/logSide k)^r-rate^r)) atTop
      (𝓝 ((1+η)*rate^r)) := by
    simpa using (tendsto_const_nhds (x := (1+η)*rate^r)).add
      ((((tendsto_const_nhds (x := rate)).add h0).pow r).sub_const (rate^r) |>.const_mul C)
  have hstrict : (1+η)*rate^r < rate^r+d := by
    have hh : η*(2*(rate^r+1)) = d := by dsimp [η]; field_simp
    nlinarith [mul_nonneg hη.le (pow_nonneg hc.le r)]
  filter_upwards [hlim.eventually_lt_const hstrict,ActualPairRisk.eventually_risk certificate,hbase,
    eventually_half,eventually_gt_atTop 0,tendsto_atTop.1 logSide_atTop 1] with k happ hrisk hbase hs hk hlog
  intro v hv
  have hpr := total_prior hv hrisk
  have hsmall : Small (policy k) (weight k) (6*k) := ⟨hs.1,fun v hv =>
    ⟨(hs.2 v hv).1,((hs.2 v hv).2).trans_lt (by norm_num)⟩⟩
  have hL : 0 < logSide k := by linarith
  have hf := finite_moment hk v hv hsmall D r η C (rate*logSide k) hη hC
    (mul_nonneg hc.le hL.le) hpr (hbase v hv)
  apply hf.trans
  have hh := mul_le_mul_of_nonneg_right happ.le (pow_nonneg hL.le r)
  have he : rate*logSide k+B = (rate+B/logSide k)*logSide k := by field_simp
  change _ ≤ (rate*logSide k)^r + d*(logSide k)^r
  change (1+η)*(rate*logSide k)^r+C*((rate*logSide k+B)^r-(rate*logSide k)^r) ≤ _
  rw [he,mul_pow,mul_pow]
  linarith only [hh]

end Wavefront.RiskMomentAssembly
