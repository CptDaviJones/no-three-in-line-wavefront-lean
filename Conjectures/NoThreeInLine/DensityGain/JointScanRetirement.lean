import Conjectures.NoThreeInLine.DensityGain.JointScanStopping

/-! The exact saved-mass identity for the rule p[v] = m[v] W[v]. -/

namespace Wavefront.JointScan

open Finset

def tried (v : Point) : List Visit → Bool
  | [] => false
  | e :: past => (decide (v = e.point) && decide (e.result ≠ .skipped)) || tried v past

/-- Every target is frozen at its own trial and forever after that trial.
Any earlier retirement or cancellation can also be encoded by zero raw coefficient. -/
noncomputable def untilTrial (raw : Point → Coeff) (v : Point) : Coeff := fun past x =>
  if x = v ∨ tried v past = true then 0 else raw v past x

noncomputable def compensatedRule {n : ℕ} (active : State n → Point → Prop)
    (m : Point → ℝ) (raw : Point → Coeff) : Rule n :=
  probabilityRule (fun s x => active s x ∧ tried x s.history = false) m
    (fun s x => stoppedWeight (untilTrial raw x) s.history)

theorem compensatedRule_some {n : ℕ} (active : State n → Point → Prop)
    (m : Point → ℝ) (raw : Point → Coeff) {s : State n} {x : Point} {p : Chance}
    (h : compensatedRule active m raw s x = some p) :
    tried x s.history = false ∧ p.val = stoppedWeight (untilTrial raw x) s.history * m x := by
  classical
  unfold compensatedRule probabilityRule at h
  split at h
  next h' =>
    have hp := Option.some.inj h
    exact ⟨h'.1.2, by rw [← hp]; exact mul_comm _ _⟩
  next => contradiction

private def Recorded (m : Point → ℝ) (raw : Point → Coeff) (v : Point) (past : List Visit) : Prop :=
  chances v past = if tried v past then stoppedWeight (untilTrial raw v) past * m v else 0

private theorem record_skip (m : Point → ℝ) (raw : Point → Coeff) (v x : Point) (past : List Visit)
    (h : Recorded m raw v past) : Recorded m raw v (⟨x,0,.skipped⟩ :: past) := by
  simpa [Recorded,chances,tried,stoppedWeight] using h

private theorem record_trial (m : Point → ℝ) (raw : Point → Coeff) (v x : Point) (past : List Visit)
    (p : ℝ) (d : Decision) (hd : d ≠ .skipped)
    (hx : tried x past = false) (hp : p = stoppedWeight (untilTrial raw x) past * m x)
    (h : Recorded m raw v past) : Recorded m raw v (⟨x,p,d⟩ :: past) := by
  unfold Recorded at h ⊢
  by_cases hv : v = x
  · subst x
    have hf := stoppedWeight_freeze (untilTrial raw v) ⟨v,p,d⟩ past (by simp [untilTrial])
    simp [hx] at h
    simp only [chances, List.map_cons,List.sum_cons,tried,decide_true,
      decide_eq_true hd,Bool.true_and,Bool.true_or, hf, ite_true]
    change p + chances v past = _
    rw [h,add_zero,hp]
  · change (if v = x then p else 0) + chances v past = _
    rw [ite_eq_right hv,zero_add,h]
    by_cases ht : tried v past = true
    · have hf := stoppedWeight_freeze (untilTrial raw v) ⟨x,p,d⟩ past (by simp [untilTrial,ht])
      simp [tried,hv,ht,hf]
    · simp [tried,hv,ht]

private theorem scan_recorded {n : ℕ} (active : State n → Point → Prop)
    (m : Point → ℝ) (raw : Point → Coeff) (v : Point) (order : List Point) (s : State n)
    (hs : Recorded m raw v s.history) :
    (scan (compensatedRule active m raw) order s).expect (fun o => chances v o.history) =
    (scan (compensatedRule active m raw) order s).expect (fun o =>
      if tried v o.history then stoppedWeight (untilTrial raw v) o.history * m v else 0) := by
  classical
  induction order generalizing s with
  | nil => exact hs
  | cons x tail ih =>
    rw [scan]
    by_cases h : x ∉ s.sites ∧ Legal n (insert x s.sites)
    · rw [dite_eq_left h]
      cases hr : compensatedRule active m raw s x with
      | none => exact ih _ (record_skip _ _ _ _ _ hs)
      | some p =>
        have hh := compensatedRule_some active m raw hr
        simp only [Tree.expect]
        rw [ih _ (record_trial m raw v x _ p.val .failure (by decide) hh.1 hh.2 hs),
          ih _ (record_trial m raw v x _ p.val .success (by decide) hh.1 hh.2 hs)]
    · rw [dite_eq_right h]
      exact ih _ (record_skip _ _ _ _ _ hs)

theorem compensated_marginal {n : ℕ} (active : State n → Point → Prop)
    (m : Point → ℝ) (raw : Point → Coeff) (v : Point) (order : List Point) :
    marginal (boardLaw (compensatedRule active m raw) order) v =
      (scan (compensatedRule active m raw) order (initial n)).expect (fun o =>
        if tried v o.history then stoppedWeight (untilTrial raw v) o.history * m v else 0) := by
  rw [marginal_as_chances]
  exact scan_recorded _ _ _ _ _ _ (by simp [Recorded,initial,chances,tried])

/-- The expected size shortfall equals the expected sum of the saved
weights at precisely the sites whose trial was skipped. The probability,
frozen weights, success indicators and skip events all live on one joint tree. -/
theorem compensated_retirement_loss {n : ℕ} (active : State n → Point → Prop)
    (m : Point → ℝ) (raw : Point → Coeff) (order : List Point)
    (hd : ∀ v s x p, compensatedRule active m raw s x = some p →
      1 - untilTrial raw v s.history x * p.val ≠ 0) :
    (∑ v ∈ board n, m v) - (boardLaw (compensatedRule active m raw) order).mean =
      (scan (compensatedRule active m raw) order (initial n)).expect (fun o =>
        ∑ v ∈ board n, if tried v o.history then 0 else
          stoppedWeight (untilTrial raw v) o.history * m v) := by
  rw [← sum_marginals, ← Finset.sum_sub_distrib, Tree.expect_sum]
  apply sum_congr rfl
  intro v _
  let t := scan (compensatedRule active m raw) order (initial n)
  let f := fun o : State n => stoppedWeight (untilTrial raw v) o.history * m v
  have hmean : t.expect f = m v := by
    dsimp only [t,f]
    rw [Tree.expect_scale, stoppedWeight_mean _ _ (hd v)]
    simp [initial,stoppedWeight]
  rw [compensated_marginal]
  nth_rw 1 [← hmean]
  change t.expect f - t.expect (fun o => if tried v o.history then f o else 0) =
    t.expect (fun o => if tried v o.history then 0 else f o)
  rw [← Tree.expect_sub]
  congr 1
  funext o
  by_cases hh : tried v o.history = true <;> simp [hh]

end Wavefront.JointScan
