import Conjectures.NoThreeInLine.DensityGain.JointScanRootedWord
import Conjectures.NoThreeInLine.DensityGain.JointScanActualRisk

namespace Wavefront.SweepApplication

open JointScan JointScan.Paper JointScan.Mixed JointScan.Mixed.Groups Finset Filter
open scoped Topology Classical

def SeparatedWord (D : ℕ) (v : Point) (l : List Tag) : Prop :=
  ∀ a ∈ insert v (SiteSet l), ∀ b ∈ insert v (SiteSet l), a ≠ b → D < lineHeight a b

noncomputable def noise (k : ℕ) : ℝ := (6*(k:ℝ))^(-margin/2)
noncomputable def farCost (D k : ℕ) : ℝ := 400*((31/5)/(D:ℝ)+1/logSide k+2*trialCap k)
noncomputable def farLimit (D : ℕ) : ℝ := 400*((31/5)/(D:ℝ))

private theorem noise_zero : Tendsto noise atTop (𝓝 0) := by
  have h := (tendsto_rpow_neg_atTop (by norm_num [margin] : 0 < margin/2)).comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0:ℝ)<6))
  change Tendsto (fun k : ℕ => (6*(k:ℝ))^(-margin/2)) atTop (𝓝 0)
  simpa [Function.comp_def,neg_div] using h

private theorem far_cost_limit (D : ℕ) : Tendsto (farCost D) atTop (𝓝 (farLimit D)) := by
  have hlog : Tendsto (fun k : ℕ => 1/logSide k) atTop (𝓝 0) := by
    simpa [Function.comp_def,one_div] using tendsto_inv_atTop_zero.comp logSide_atTop
  have h := ((hlog.const_add ((31/5)/(D:ℝ))).add (trialCap_zero.const_mul 2)).const_mul 400
  change Tendsto (fun k : ℕ => 400*((31/5)/(D:ℝ)+1/logSide k+2*trialCap k)) atTop _
  simpa [farLimit] using h

private theorem far_limit_zero : Tendsto farLimit atTop (𝓝 0) := by
  have hi := tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  change Tendsto (fun D : ℕ => 400*((31/5)/(D:ℝ))) atTop (𝓝 0)
  simpa [Function.comp_def,div_eq_mul_inv] using (hi.const_mul ((31:ℝ)/5)).const_mul 400

/-- Fixed-word input to the kth-moment expansion, including repeated
sites and zero masses. The cutoff is independent of board size.
The first occurrence of every site pays its mass, every later one pays one. -/
theorem rooted_word_bounds (r : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ D : ℕ, 0 < D ∧ ∃ C : ℝ, 0 < C ∧ ∀ᶠ k : ℕ in atTop,
    ∀ v ∈ board (6*k), ∀ l : List Tag, (∀ t ∈ l, t.site ∈ board (6*k)) →
      v ∉ ids l → l.length ≤ r →
      (tree k).expect (rootedPay (policy k) v l) ≤ C * extension (fun _ => 1) (weight k) ∅ l ∧
      (SeparatedWord D v l → (tree k).expect (rootedPay (policy k) v l) ≤
        (1+η)*extension (fun _ => 1) (weight k) ∅ l) := by
  let B : ℝ := 4*((r+1).choose 2)
  have hB : 0 ≤ B := by dsimp [B];positivity
  have hDlim : Tendsto (fun D : ℕ => Real.exp (B*farLimit D)) atTop (𝓝 1) := by
    simpa [Function.comp_def] using (Real.continuous_exp.tendsto (B*0)).comp (far_limit_zero.const_mul B)
  obtain ⟨D,hD,heD⟩ := ((eventually_gt_atTop 0).and
    (hDlim.eventually_lt_const (show 1 < 1+η by linarith))).exists
  have hcoeff : Tendsto (fun k : ℕ => Real.exp (B*(noise k+trialCap k+farCost D k))) atTop
      (𝓝 (Real.exp (B*farLimit D))) := by
    simpa [Function.comp_def] using (Real.continuous_exp.tendsto _).comp
      (((noise_zero.add trialCap_zero).add (far_cost_limit D)).const_mul B)
  refine ⟨D,hD,Real.exp (B*1202),Real.exp_pos _,?_⟩
  filter_upwards [hcoeff.eventually_lt_const heD,eventual_line_budget,eventually_half,
      (trialCap_zero.eventually_le_const (by norm_num : (0:ℝ)<1/2)),
      (noise_zero.eventually_le_const zero_lt_one),(tendsto_atTop.1 logSide_atTop 1),
      eventually_gt_atTop 0] with k he hlines hh hcap hnoise hlog hk
  intro v hv l hl hne hklen
  have hsmall : Small (policy k) (weight k) (6*k) :=
    ⟨hh.1,fun v hv => ⟨(hh.2 v hv).1,((hh.2 v hv).2).trans_lt (by norm_num)⟩⟩
  have hsub : insert v (SiteSet l) ⊆ board (6*k) := by
    apply insert_subset hv
    intro x hx
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
    exact hl _ ht
  have hbd (x : Point) (hx : x ∈ radialOrder (6*k)) : x ∈ board (6*k) := by
    simpa [board] using (mem_radialOrder _ _).mp hx
  have hβ : 0 ≤ trialCap k := by unfold trialCap;positivity
  have hmass : 0 ≤ extension (fun _ => 1) (weight k) ∅ l := by
    rw [newTags_product];exact prod_nonneg fun i _ => weight_nonneg k i
  have hN : (((6*k:ℕ):ℝ)^(-margin/2)) = noise k := by simp [noise]
  have hb (L : ℝ) (hL : 0 ≤ L)
      (hbound : ∀ a ∈ insert v (SiteSet l), ∀ b ∈ insert v (SiteSet l), a ≠ b →
        ∀ o : State (6*k), Path (paperRule (policy k) (weight k)) (radialOrder (6*k)) (initial (6*k)) o →
          total (lineChance a b) o.history ≤ L) :
      (tree k).expect (rootedPay (policy k) v l) ≤ Real.exp (B*(noise k+trialCap k+L)) *
        extension (fun _ => 1) (weight k) ∅ l := by
    simpa only [hN,B,tree,policy] using rooted_word margin (weight k) hsmall (weight_nonneg k) v hv l
      hl hne r hklen (radialOrder (6*k)) hbd (trialCap k) L ⟨hβ,hcap⟩ hL
      (fun x _ => trialCap_covers k hk x) hbound
  constructor
  · refine (hb 1200 (by norm_num) (fun a ha b hb' hn o hp => (hlines _ (hsub ha) _ (hsub hb') hn o hp).2)).trans ?_
    apply mul_le_mul_of_nonneg_right _ hmass
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ hB
    linarith
  · intro hsep
    have hlog' : 0 ≤ 1/logSide k := div_nonneg zero_le_one (by linarith)
    have hL : 0 ≤ farCost D k := by unfold farCost; positivity
    apply (hb (farCost D k) hL ?_).trans (mul_le_mul_of_nonneg_right he.le hmass)
    intro a ha b hb' hn o hp
    apply (hlines _ (hsub ha) _ (hsub hb') hn o hp).1.trans
    have hH : (D:ℝ) ≤ lineHeight a b := by exact_mod_cast (hsep a ha b hb' hn).le
    have hdiv := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 31/5)
      (by exact_mod_cast hD : 0 < (D:ℝ)) hH
    unfold farCost
    linarith

end Wavefront.SweepApplication
