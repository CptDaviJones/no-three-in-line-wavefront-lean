import Conjectures.NoThreeInLine.DensityGain.JointScan

namespace Wavefront.JointScan

open Finset

inductive Step {n : ℕ} (rule : Rule n) (x : Point) (s : State n) : State n → Prop where
  | skip (h : ¬(x ∉ s.sites ∧ Legal n (insert x s.sites)) ∨ rule s x = none) :
    Step rule x s {s with history := ⟨x,0,.skipped⟩ :: s.history}
  | failure (p : Chance) (h : rule s x = some p) :
    Step rule x s {s with history := ⟨x,p.val,.failure⟩ :: s.history}
  | success (p : Chance) (h : rule s x = some p) (h' : Legal n (insert x s.sites)) :
    Step rule x s ⟨⟨x,p.val,.success⟩ :: s.history,insert x s.sites,h'⟩

inductive Path {n : ℕ} (rule : Rule n) : List Point → State n → State n → Prop where
  | nil (s : State n) : Path rule [] s s
  | cons {x : Point} {tail : List Point} {s s' o : State n} :
    Step rule x s s' → Path rule tail s' o → Path rule (x::tail) s o

theorem path_of_support {n : ℕ} (rule : Rule n) (order : List Point) (s o : State n)
    [DecidableEq (State n)] (ho : o ∈ (scan rule order s).support id) : Path rule order s o := by
  classical
  induction order generalizing s with
  | nil =>
    simpa [scan,Tree.support] using (show o = s → Path rule [] s o from fun h =>
      h ▸ Path.nil o) (by simpa [scan,Tree.support] using ho)
  | cons x tail ih =>
    rw [scan] at ho
    by_cases h : x ∉ s.sites ∧ Legal n (insert x s.sites)
    · rw [dite_eq_left h] at ho
      cases hr : rule s x with
      | none =>
        rw [hr] at ho
        exact .cons (.skip (Or.inr hr)) (ih _ ho)
      | some p =>
        rw [hr] at ho
        rcases mem_union.mp ho with hf | hs
        · exact .cons (.failure p hr) (ih _ hf)
        · exact .cons (.success p hr h.2) (ih _ hs)
    · rw [dite_eq_right h] at ho
      exact .cons (.skip (Or.inl h)) (ih _ ho)

theorem Step.history_points {n : ℕ} {rule : Rule n} {x : Point} {s o : State n}
    (h : Step rule x s o) :
    o.history.map Visit.point = x :: s.history.map Visit.point := by cases h <;> rfl

theorem Path.history_points {n : ℕ} {rule : Rule n} {order : List Point} {s o : State n}
    (h : Path rule order s o) :
    o.history.map Visit.point = order.reverse ++ s.history.map Visit.point := by
  induction h with
  | nil => simp
  | cons hs _ ih => rw [ih,hs.history_points]; simp

theorem Path.invariant {n : ℕ} {rule : Rule n} {order : List Point} {s o : State n}
    (h : Path rule order s o) {P : State n → Prop} (hs : P s)
    (step : ∀ x S S', Step rule x S S' → P S → P S') : P o := by
  induction h with
  | nil => exact hs
  | cons he _ ih => exact ih (step _ _ _ he hs)

end Wavefront.JointScan
