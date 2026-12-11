import Conjectures.NoThreeInLine.DensityGain.JointScanPaper

/-! Equations (5) and (6) are computed from the actual reversed visit log.
The first failure stops the entire remaining sweep, including sites not
lying on the line or pair which caused the cancellation. -/

namespace Wavefront.JointScan.Paper

open Finset

structure LineState where
  F : ℝ
  S : ℝ

noncomputable def occupation (v w : Point) (past : List Visit) : ℕ := by
  classical
  exact ((selected past).filter (col v w)).card

/-- F is the conditional line factor up to saturation, S the sum of p/F
over all trials on the line, including the final increment. -/
noncomputable def lineTrace (H : ℕ) (v w : Point) : List Visit → LineState
  | [] => ⟨1,0⟩
  | e :: past => by
    classical
    let b := lineTrace H v w past
    let j := occupation v w past
    let a : ℝ := if j = 0 then (if lineHeight v w ≤ H then 1/2 else 0) else 1
    exact if e.result ≠ .skipped ∧ col v w e.point then
      ⟨if j < 2 then b.F * factor a e else b.F, b.S + e.chance/b.F⟩ else b

noncomputable def lineMass (n : ℕ) (m : Point → ℝ) (v w : Point) : ℝ := by
  classical
  exact ∑ x ∈ (board n).filter (col v w), m x

noncomputable def pairIncrement (P : Policy) (v w : Point) (e : Visit) (past : List Visit) : ℝ := by
  classical
  exact if e.result ≠ .skipped ∧ ¬ col v w e.point ∧
      v ∉ past.map Visit.point ∧ w ∉ past.map Visit.point ∧
      (ledger P v past).phase = .live ∧ (ledger P w past).phase = .live ∧
      0 < geom P.H v past e.point ∧ 0 < geom P.H w past e.point then e.chance else 0

noncomputable def pairTrace (P : Policy) (v w : Point) : List Visit → ℝ
  | [] => 0
  | e :: past => pairTrace P v w past + pairIncrement P v w e past

def occurred (P : Policy) : List Visit → Prop
  | [] => False
  | e :: past => P.cancel (e::past) = true ∨ occurred P past

def quiet (P : Policy) : Policy := {P with cancel := fun _ => false}

theorem quiet_ledger (P : Policy) (v : Point) (past : List Visit) (h : ¬occurred P past) :
    ledger P v past = ledger (quiet P) v past := by
  induction past with
  | nil => rfl
  | cons e past ih =>
    have ht : ¬occurred P past := fun hc => h (Or.inr hc)
    have hn : P.cancel (e::past) = false := Bool.eq_false_iff.mpr (fun hc => h (Or.inl hc))
    have he := ih ht
    have hc (q) : coef P v past e.point q = coef (quiet P) v past e.point q := rfl
    have hh (q w) : nextPhase P v e past q w = nextPhase (quiet P) v e past q w := by
      simp [nextPhase,quiet,hn]
    simp only [ledger,he,hc,hh]

theorem quiet_increment (P : Policy) (v w : Point) (e : Visit) (past : List Visit)
    (h : ¬occurred P past) :
    pairIncrement P v w e past = pairIncrement (quiet P) v w e past := by
  classical
  have hv := congrArg Account.phase (quiet_ledger P v past h)
  have hw := congrArg Account.phase (quiet_ledger P w past h)
  have hH : (quiet P).H = P.H := rfl
  unfold pairIncrement
  split_ifs with h₁ h₂ h₂
  · rfl
  · exfalso; apply h₂; simpa only [←hv,←hw,hH] using h₁
  · exfalso; apply h₁; simpa only [hv,hw,hH] using h₂
  · rfl

/-- Includes the very trial causing cancellation. Earlier phases can be
computed using the policy with cancellation disabled up to that step. -/
theorem quiet_pairTrace (P : Policy) (v w : Point) (e : Visit) (past : List Visit)
    (h : ¬occurred P past) :
    pairTrace P v w (e::past) = pairTrace (quiet P) v w (e::past) := by
  rw [pairTrace,pairTrace,quiet_increment P v w e past h]
  congr 1
  induction past with
  | nil => rfl
  | cons d past ih =>
    have ht : ¬occurred P past := fun hc => h (Or.inr hc)
    rw [pairTrace,pairTrace,quiet_increment P v w d past ht,ih ht]

theorem occurred_not_live (P : Policy) (v : Point) (past : List Visit) (hc : occurred P past) :
    (ledger P v past).phase ≠ .live := by
  induction past with
  | nil => contradiction
  | cons e past ih =>
    intro hl
    rcases hc with hh|hh
    · change nextPhase _ _ _ _ _ _ = _ at hl
      simp only [nextPhase,hh,ite_true] at hl
      split_ifs at hl
      simp_all
    · exact ih hh (live_step hl).1

theorem every_later_trial_skipped {n : ℕ} (P : Policy) (m : Point → ℝ) (s : State n)
    (hc : occurred P s.history) (x : Point) : paperRule P m s x = none := by
  classical
  have hl := occurred_not_live P x s.history hc
  simp [paperRule, compensatedRule,probabilityRule,enabled,hl]

def noCancel (H : ℕ) (K : ℝ) : Policy := ⟨H,K,fun _ => false⟩

/-- The first comparison is the test on each affine line, and the second
is the common-trial test on each pair of distinct sites. -/
def breaches (n : ℕ) (ε : ℝ) (m : Point → ℝ) (P : Policy) (past : List Visit) : Prop :=
  ∃ v ∈ board n, ∃ w ∈ board n, v ≠ w ∧
    (lineMass n m v w + 1/Real.log n < (lineTrace P.H v w past).S ∨
      (n:ℝ) ^ (-ε/2) < pairTrace P v w past)

noncomputable def criterion (n : ℕ) (ε : ℝ) (m : Point → ℝ) : Policy := by
  classical
  let K := (n:ℝ) ^ (1-ε)
  exact ⟨3,K,fun past => decide (breaches n ε m (noCancel 3 K) past)⟩

theorem criterion_height (n : ℕ) (ε : ℝ) (m : Point → ℝ) : (criterion n ε m).H = 3 := rfl

theorem criterion_test (n : ℕ) (ε : ℝ) (m : Point → ℝ) (e : Visit) (past : List Visit)
    (h : ¬occurred (criterion n ε m) past) :
    (criterion n ε m).cancel (e::past) = true ↔ breaches n ε m (criterion n ε m) (e::past) := by
  classical
  let P := criterion n ε m
  change decide (breaches n ε m (quiet P) (e::past)) = true ↔ breaches n ε m P (e::past)
  rw [decide_eq_true_eq]
  constructor
  · rintro ⟨v,hv,w,hw,hn,hb⟩
    rw [← quiet_pairTrace P v w e past h] at hb
    exact ⟨v,hv,w,hw,hn,hb⟩
  · rintro ⟨v,hv,w,hw,hn,hb⟩
    rw [quiet_pairTrace P v w e past h] at hb
    exact ⟨v,hv,w,hw,hn,hb⟩

theorem criterion_halts {n : ℕ} (ε : ℝ) (m : Point → ℝ) (s : State n)
    {e : Visit} {past : List Visit} (hs : s.history = e::past)
    (h : ¬occurred (criterion n ε m) past) (hbad : breaches n ε m (criterion n ε m) (e::past))
    (x : Point) : paperRule (criterion n ε m) m s x = none := by
  apply every_later_trial_skipped
  rw [hs]
  exact Or.inl ((criterion_test n ε m e past h).mpr hbad)

end Wavefront.JointScan.Paper
