import Conjectures.NoThreeInLine.DensityGain.JointScanTests

namespace Wavefront.JointScan.Paper

open Finset

def Half : List Visit → Prop := fun past => ∀ e ∈ past, 0 ≤ e.chance ∧ e.chance ≤ 1/2

theorem half_cons (e : Visit) (past : List Visit) :
    Half (e::past) ↔ (0 ≤ e.chance ∧ e.chance ≤ 1/2) ∧ Half past := by simp [Half]

theorem half_valid {past : List Visit} (h : Half past) : valid past :=
  fun e he => ⟨(h e he).1, (h e he).2.trans (by norm_num)⟩

theorem factor_le_two (b : ℝ) (e : Visit) (hb : 0 ≤ b ∧ b ≤ 1)
    (hp : 0 ≤ e.chance ∧ e.chance ≤ 1/2) : factor b e ≤ 2 := by
  have h := mul_le_mul_of_nonneg_right hb.2 hp.1
  have hd : 0 < 1-b*e.chance := by linarith [hp.2]
  cases he : e.result with
  | skipped => norm_num [factor,he]
  | failure =>
    simp only [factor,he]
    apply (div_le_iff₀ hd).mpr
    linarith [hp.2]
  | success =>
    simp only [factor,he]
    apply (div_le_iff₀ hd).mpr
    linarith [hp.2,hb.1]

theorem weight_le_two_limit (P : Policy) (v : Point) (past : List Visit)
    (hK : 1 < P.limit) (hp : Half past) : (ledger P v past).weight ≤ 2*P.limit := by
  induction past with
  | nil => change 1 ≤ 2*P.limit; linarith
  | cons e past ih =>
    obtain ⟨he,hp'⟩ := (half_cons _ _).mp hp
    by_cases h : (ledger P v past).phase = .live
    · have hlt := live_bounds hK h
      have hnn := weight_nonneg P v past (half_valid hp')
      have hf := factor_le_two _ e (coef_bounds P v past e.point (ledger P v past).phase) he
      exact (mul_le_mul_of_nonneg_left hf hnn).trans (by linarith)
    · simpa [ledger,coef,h,factor_zero] using ih hp'

theorem paperRule_half {n : ℕ} (P : Policy) (m : Point → ℝ) {s : State n} {x : Point}
    {p : Chance} (hK : 1 < P.limit) (hm : 0 ≤ m x ∧ m x * P.limit ≤ 1/2)
    (h : paperRule P m s x = some p) : p.val ≤ 1/2 := by
  classical
  unfold paperRule compensatedRule probabilityRule at h
  split at h
  next h' =>
    have he := Option.some.inj h
    rw [← he]
    change m x * stoppedWeight (untilTrial (raw P) x) s.history ≤ 1/2
    rw [weight_eq]
    exact (mul_le_mul_of_nonneg_left (live_bounds hK h'.1.1.1).le hm.1).trans hm.2
  next => contradiction

theorem path_half {n : ℕ} {P : Policy} {m : Point → ℝ} (hK : 1 < P.limit)
    (hm : ∀ x ∈ board n, 0 ≤ m x ∧ m x * P.limit ≤ 1/2)
    {order : List Point} {s o : State n} (h : Path (paperRule P m) order s o)
    (hx : ∀ x ∈ order, x ∈ board n) (hp : Half s.history) : Half o.history := by
  induction h with
  | nil => exact hp
  | @cons x tail s s' o hs _ ih =>
    apply ih (fun y hy => hx y (List.mem_cons_of_mem _ hy))
    have hmass := hm x (hx _ (List.mem_cons_self ..))
    cases hs with
    | skip => exact (half_cons _ _).mpr ⟨by norm_num,hp⟩
    | failure p hh | success p hh _ =>
      exact (half_cons _ _).mpr ⟨⟨p.property.1,paperRule_half P m hK hmass hh⟩,hp⟩

theorem cancelled_implies_occurred (P : Policy) (v : Point) (past : List Visit)
    (h : (ledger P v past).phase = .cancelled) : occurred P past := by
  induction past with
  | nil => contradiction
  | cons e past ih =>
    change nextPhase _ _ _ _ _ _ = _ at h
    unfold nextPhase at h
    split_ifs at h
    · exact Or.inr (ih h)
    · exact Or.inl (by assumption)

noncomputable def cancelIndicator (P : Policy) (past : List Visit) : ℝ := by
  classical
  exact if occurred P past then 1 else 0

theorem cancel_mass_le {n : ℕ} {P : Policy} {m : Point → ℝ} (hK : 1 < P.limit)
    (hm : ∀ x ∈ board n, 0 ≤ m x ∧ m x * P.limit ≤ 1/2)
    {o : State n} (h : Path (paperRule P m) (radialOrder n) (initial n) o) :
    phaseMass P m o .cancelled ≤ cancelIndicator P o.history * (2*P.limit*(∑ v ∈ board n, m v)) := by
  classical
  have hp := path_half hK hm h (fun x hx => by simpa [board] using (mem_radialOrder _ _).mp hx)
    (by simp [initial,Half])
  by_cases hc : occurred P o.history
  · simp only [cancelIndicator,hc,ite_true,one_mul,phaseMass,Finset.mul_sum]
    apply sum_le_sum
    intro v hv
    split_ifs
    · exact mul_le_mul_of_nonneg_right (weight_le_two_limit P v _ hK hp) (hm v hv).1
    · exact mul_nonneg (by linarith) (hm v hv).1
  · simp only [cancelIndicator,hc,ite_false,zero_mul,phaseMass]
    apply le_of_eq
    apply sum_eq_zero
    intro v hv
    rw [ite_eq_right (fun he => hc (cancelled_implies_occurred _ _ _ he))]

theorem cancel_expect_le {n : ℕ} {P : Policy} {m : Point → ℝ} (hK : 1 < P.limit)
    (hm : ∀ x ∈ board n, 0 ≤ m x ∧ m x * P.limit ≤ 1/2) :
    (scan (paperRule P m) (radialOrder n) (initial n)).expect (fun o => phaseMass P m o .cancelled)
      ≤ (scan (paperRule P m) (radialOrder n) (initial n)).expect
        (fun o => cancelIndicator P o.history) * (2*P.limit*(∑ v ∈ board n, m v)) := by
  classical
  rw [← Tree.expect_scale]
  apply expect_le_of_support
  intro o ho
  exact cancel_mass_le hK hm (path_of_support _ _ _ _ ho)

end Wavefront.JointScan.Paper
