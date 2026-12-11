import Conjectures.NoThreeInLine.DensityGain.JointScanTests

namespace Wavefront.JointScan.Paper

/-- All recorded probabilities of actual trials at x are bounded by m(x)K
before retirement, including the last trial causing a test failure. -/
theorem trial_chance_le {n : ℕ} (P : Policy) (m : Point → ℝ) (hK : 1 < P.limit)
    {s : State n} {x : Point} {p : Chance} (hm : 0 ≤ m x)
    (hp : paperRule P m s x = some p) : p.val ≤ m x * P.limit := by
  have hw := (compensatedRule_some (enabled P m) m (raw P) hp).2
  have hl : (ledger P x s.history).phase = .live := by
    classical
    unfold paperRule compensatedRule probabilityRule at hp
    split at hp
    next h => exact h.1.1.1
    next => contradiction
  rw [hw,weight_eq,mul_comm]
  exact mul_le_mul_of_nonneg_left (live_bounds hK hl).le hm

theorem pairTrace_before_breach {n : ℕ} (ε : ℝ) (m : Point → ℝ) (v w : Point)
    (hv : v ∈ board n) (hw : w ∈ board n) (hne : v ≠ w)
    (h : List Visit) (hc : ¬occurred (criterion n ε m) h) :
    pairTrace (criterion n ε m) v w h ≤ (n:ℝ)^(-ε/2) := by
  cases h with
  | nil => exact Real.rpow_nonneg (Nat.cast_nonneg _) _
  | cons e past =>
    have hp : ¬occurred (criterion n ε m) past := fun b => hc (Or.inr b)
    have hnext : ¬breaches n ε m (criterion n ε m) (e::past) :=
      fun b => hc (Or.inl ((criterion_test n ε m e past hp).mpr b))
    exact le_of_not_gt (fun b => hnext ⟨v,hv,w,hw,hne,Or.inr b⟩)

private theorem pairIncrement_le (P : Policy) (v w : Point) (e : Visit) (h : List Visit)
    (hp : 0 ≤ e.chance) : pairIncrement P v w e h ≤ e.chance := by
  unfold pairIncrement
  split
  · exact le_rfl
  · exact hp

/-- Once a breach has occurred every later turn is skipped. Hence the
overshoot is at most the single last probability, even when the identity
of the failing pair changes between paths. -/
theorem pairTrace_overshoot {n : ℕ} (ε : ℝ) (m : Point → ℝ) (v w : Point)
    (hv : v ∈ board n) (hw : w ∈ board n) (hne : v ≠ w) (β : ℝ) (hβ : 0 ≤ β)
    (hK : 1 < (criterion n ε m).limit) (order : List Point)
    (hm : ∀ x ∈ order, 0 ≤ m x ∧ m x * (criterion n ε m).limit ≤ β)
    (o : State n) (path : Path (paperRule (criterion n ε m) m) order (initial n) o) :
    pairTrace (criterion n ε m) v w o.history ≤ (n:ℝ)^(-ε/2) + β := by
  let P := criterion n ε m
  have run (order : List Point) (s o : State n) (pth : Path (paperRule P m) order s o)
      (hm : ∀ x ∈ order, 0 ≤ m x ∧ m x * P.limit ≤ β)
      (hs : pairTrace P v w s.history ≤ (n:ℝ)^(-ε/2) + β) :
      pairTrace P v w o.history ≤ (n:ℝ)^(-ε/2) + β := by
    induction pth with
    | nil => exact hs
    | @cons x tail s s' o step rest ih =>
      apply ih (fun y hy => hm y (List.mem_cons_of_mem _ hy))
      have cb (p : Chance) (d : Decision) (hp : paperRule P m s x = some p) :
          pairTrace P v w (⟨x,p.val,d⟩ :: s.history) ≤ (n:ℝ)^(-ε/2) + β := by
        have hquiet : ¬occurred P s.history := by
          intro h
          have := every_later_trial_skipped P m s h x
          simp [this] at hp
        have hc := pairTrace_before_breach ε m v w hv hw hne s.history hquiet
        have hm' := hm x (List.mem_cons_self ..)
        have h1 := (pairIncrement_le P v w (⟨x,p.val,d⟩ : Visit) s.history p.property.1).trans
          ((trial_chance_le P m hK hm'.1 hp).trans hm'.2)
        exact add_le_add hc h1
      cases step with
      | skip h => simpa [pairTrace,pairIncrement] using hs
      | failure p hp => exact cb p .failure hp
      | success p hp _ => exact cb p .success hp
  exact run order (initial n) o path hm (by
    simp only [initial,pairTrace]
    exact add_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) hβ)

end Wavefront.JointScan.Paper

