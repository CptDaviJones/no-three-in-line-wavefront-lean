import Conjectures.NoThreeInLine.DensityGain.JointScanWeightBound

namespace Wavefront.JointScan.Paper

open Finset
open scoped Classical

theorem col_of_same {v w a b c : Point} (hn : v ≠ w)
    (ha : col v w a) (hb : col v w b) (hc : col v w c) : col a b c := by
  unfold col at *
  by_cases hx : (w.1:ℤ)-v.1 = 0
  · have hy : (w.2:ℤ)-v.2 ≠ 0 := by
      intro hz; exact hn (Prod.ext (by omega) (by omega))
    apply mul_left_cancel₀ hy
    linear_combination ((b.2:ℤ)-a.2)*hc - ((c.2:ℤ)-a.2)*hb + ((c.2:ℤ)-b.2)*ha
  · apply mul_left_cancel₀ hx
    linear_combination ((b.1:ℤ)-a.1)*hc - ((c.1:ℤ)-a.1)*hb + ((c.1:ℤ)-b.1)*ha

theorem trial_unsaturated {n : ℕ} (P : Policy) (m : Point → ℝ) {v w x : Point} (hn : v ≠ w)
    (hc : col v w x) (s : State n) (p : Chance) (hg : paperRule P m s x = some p) :
    occupation v w s.history < 2 := by
  classical
  have hl : (ledger P x s.history).phase = .live := by
    unfold paperRule compensatedRule probabilityRule at hg
    split at hg
    next h => exact h.1.1.1
    next => contradiction
  have ht := (compensatedRule_some (enabled P m) m (raw P) hg).1
  have hu := live_unblocked P x s.history hl ht
  apply Nat.lt_of_not_ge
  intro h
  have hcard : 1 < ((selected s.history).filter (col v w)).card := h
  obtain ⟨a,ha,b,hb,hab⟩ := Finset.one_lt_card.mp hcard
  exact hu ⟨a,(mem_filter.mp ha).1,b,(mem_filter.mp hb).1,hab,
    col_of_same hn hc (mem_filter.mp ha).2 (mem_filter.mp hb).2⟩

def Fresh : List Visit → Prop
  | [] => True
  | e::past => (e.result = .success → e.point ∉ selected past) ∧ Fresh past

theorem path_fresh {n : ℕ} {P : Policy} {m : Point → ℝ} {s o : State n} {order : List Point}
    (path : Path (paperRule P m) order s o) (hf : Fresh s.history) : Fresh o.history := by
  apply path.invariant (P := fun o => Fresh o.history) hf
  intro x s o st hi
  cases st with
  | skip | failure => exact ⟨by simp,hi⟩
  | success p hp _ =>
    refine ⟨fun _ h => ?_,hi⟩
    have ht := (compensatedRule_some (enabled P m) m (raw P) hp).1
    simp [tried_of_mem_selected h] at ht

theorem occupation_cons (v w : Point) (e : Visit) (past : List Visit)
    (hf : e.result = .success → e.point ∉ selected past) :
    occupation v w (e::past) = occupation v w past +
      (if e.result = .success ∧ col v w e.point then 1 else 0) := by
  classical
  by_cases he : e.result = .success
  · have hx : e.point ∉ ((selected past).filter (col v w)) := fun h => hf he (mem_filter.mp h).1
    by_cases hc : col v w e.point <;> simp [occupation,selected,he,hc,filter_insert,hx]
  · simp [occupation,selected,he]

private theorem fail_factor_ge_one (b : ℝ) (e : Visit) (he : e.result = .failure)
    (hb : 0 ≤ b ∧ b ≤ 1) (hp : 0 ≤ e.chance ∧ e.chance ≤ 1/2) : 1 ≤ factor b e := by
  have ht := mul_le_mul_of_nonneg_right hb.2 hp.1
  have hd : 0 < 1-b*e.chance := by linarith [hp.2]
  simp only [factor,he]
  apply (le_div_iff₀ hd).mpr
  linarith [mul_nonneg hb.1 hp.1]

private theorem first_factor_ge_half (b : ℝ) (e : Visit) (he : e.result = .success)
    (hb : 0 ≤ b ∧ b ≤ 1/2) (hp : 0 ≤ e.chance ∧ e.chance ≤ 1/2) : 1/2 ≤ factor b e := by
  have ht := mul_le_mul_of_nonneg_right (show b ≤ 1 by linarith [hb.2]) hp.1
  have hd : 0 < 1-b*e.chance := by linarith [hp.2]
  simp only [factor,he]
  apply (le_div_iff₀ hd).mpr
  linarith [mul_nonneg hb.1 hp.1,hb.2]

/-- Every failure increases F before saturation. A first success on a short
line can reduce it by at most a factor of two. -/
theorem unsaturated_factor (H : ℕ) (v w : Point) (past : List Visit)
    (hf : Fresh past) (hp : Half past) :
    (occupation v w past = 0 → 1 ≤ (lineTrace H v w past).F) ∧
      (occupation v w past = 1 → 1/2 ≤ (lineTrace H v w past).F) := by
  classical
  induction past with
  | nil => simp [occupation,selected,lineTrace]
  | cons e past ih =>
    have hj := occupation_cons v w e past hf.1
    obtain ⟨hpp,hp'⟩ := (half_cons _ _).mp hp
    obtain ⟨ih0,ih1⟩ := ih hf.2 hp'
    by_cases hh : e.result ≠ .skipped ∧ col v w e.point
    · have hskip := hh.1
      cases he : e.result with
      | skipped => contradiction
      | failure =>
        simp [he] at hj
        rw [hj]
        constructor
        · intro hz
          rw [lineTrace,ite_eq_left hh]
          simp only [hz,Nat.zero_lt_succ,ite_true]
          have hb : 0 ≤ (if lineHeight v w ≤ H then (1:ℝ)/2 else 0) ∧
              (if lineHeight v w ≤ H then (1:ℝ)/2 else 0) ≤ 1 := by split_ifs <;> norm_num
          have hge := ih0 hz
          exact hge.trans (le_mul_of_one_le_right (by linarith)
            (fail_factor_ge_one _ e he hb hpp))
        · intro hz
          rw [lineTrace,ite_eq_left hh]
          simp only [ite_true,hz,show (1:ℕ) < 2 by decide, Nat.one_ne_zero,ite_false]
          have hge := ih1 hz
          exact hge.trans (le_mul_of_one_le_right (by linarith)
            (fail_factor_ge_one 1 e he (by norm_num) hpp))
      | success =>
        simp [he,hh.2] at hj
        constructor
        · intro hz; omega
        · intro hz
          have hj0 : occupation v w past = 0 := by omega
          rw [lineTrace,ite_eq_left hh]
          simp only [ite_true,hj0,Nat.zero_lt_succ]
          have hb : 0 ≤ (if lineHeight v w ≤ H then (1:ℝ)/2 else 0) ∧
              (if lineHeight v w ≤ H then (1:ℝ)/2 else 0) ≤ 1/2 := by split_ifs <;> norm_num
          have hfac := first_factor_ge_half _ e he hb hpp
          exact (by simpa using
            mul_le_mul (ih0 hj0) hfac (by norm_num : (0:ℝ) ≤ 1/2) (by linarith [ih0 hj0]))
    · have hn : ¬(e.result = .success ∧ col v w e.point) := by
        intro h; exact hh ⟨by simp [h.1],h.2⟩
      simp [hn] at hj
      simpa only [lineTrace,hh,ite_false,hj] using And.intro ih0 ih1

end Wavefront.JointScan.Paper
