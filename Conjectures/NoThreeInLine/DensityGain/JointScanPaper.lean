import Conjectures.NoThreeInLine.DensityGain.JointScanLedger
import Conjectures.NoThreeInLine.DensityGain.JointScanPath

namespace Wavefront.JointScan.Paper

open Finset

def enabled {n : ℕ} (P : Policy) (m : Point → ℝ) (s : State n) (x : Point) : Prop :=
  (ledger P x s.history).phase = .live ∧ m x * (ledger P x s.history).weight < 1

noncomputable def paperRule {n : ℕ} (P : Policy) (m : Point → ℝ) : Rule n :=
  compensatedRule (enabled P m) m (raw P)

theorem paperRule_lt {n : ℕ} (P : Policy) (m : Point → ℝ) {s : State n} {x : Point}
    {p : Chance} (h : paperRule P m s x = some p) : p.val < 1 := by
  classical
  unfold paperRule compensatedRule probabilityRule at h
  split at h
  next h' =>
    have hp := Option.some.inj h
    rw [← hp]
    simpa [weight_eq] using h'.1.1.2
  next => contradiction

theorem denominator {n : ℕ} (P : Policy) (m : Point → ℝ) (v : Point)
    (s : State n) (x : Point) (p : Chance) (h : paperRule P m s x = some p) :
    1 - untilTrial (raw P) v s.history x * p.val ≠ 0 :=
  denom_ne_zero (paperRule P m) _ (fun past y => (coef_bounds P v past y _).2)
    (fun _ _ _ hh => paperRule_lt P m hh) s x p h

variable {n : ℕ}

def Small (P : Policy) (m : Point → ℝ) (n : ℕ) : Prop :=
  1 < P.limit ∧ ∀ x ∈ board n, 0 ≤ m x ∧ m x * P.limit < 1

theorem may_try (P : Policy) (m : Point → ℝ) (hsmall : Small P m n) (s : State n)
    (hs : s.sites = selected s.history) (hval : valid s.history)
    (x : Point) (hx : x ∈ board n) (h : (ledger P x s.history).phase = .live)
    (ht : tried x s.history = false) :
    (x ∉ s.sites ∧ Legal n (insert x s.sites)) ∧ ∃ p, paperRule P m s x = some p := by
  have hw := weight_nonneg P x s.history hval
  have hm := hsmall.2 x hx
  have hlt : m x * (ledger P x s.history).weight < 1 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (live_bounds hsmall.1 h).le hm.1) hm.2
  have hv : x.1 < n ∧ x.2 < n := by simpa [board] using hx
  refine ⟨⟨?_,legal_insert s.legal hv (hs ▸ live_unblocked P x s.history h ht)⟩,?_⟩
  · intro hm'
    have := tried_of_mem_selected (hs ▸ hm')
    simp [ht] at this
  · let p : Chance := ⟨_,mul_nonneg hm.1 hw,hlt.le⟩
    refine ⟨p,?_⟩
    unfold paperRule compensatedRule
    have hg : 0 ≤ m x * stoppedWeight (untilTrial (raw P) x) s.history ∧
        m x * stoppedWeight (untilTrial (raw P) x) s.history ≤ 1 := by
      rw [weight_eq]; exact p.property
    simpa only [p,weight_eq] using probabilityRule_active
      (fun S y => enabled P m S y ∧ tried y S.history = false) m
      (fun S y => stoppedWeight (untilTrial (raw P) y) S.history) s x
      ⟨⟨h,hlt⟩,ht⟩ hg

def Traced (P : Policy) (n : ℕ) (past : List Visit) : Prop :=
  ∀ v ∈ board n, v ∈ past.map Visit.point → tried v past = false → (ledger P v past).phase ≠ .live

structure Coherent (P : Policy) (s : State n) : Prop where
  selected_eq : s.sites = selected s.history
  valid : valid s.history
  traced : Traced P n s.history

private theorem traced_cons (P : Policy) (past : List Visit) (e : Visit)
    (hprev : Traced P n past) (hskip : e.result = .skipped → e.point ∈ board n →
      tried e.point past = false → (ledger P e.point past).phase ≠ .live) :
    Traced P n (e::past) := by
  intro v hv hseen hfalse hlive
  have ht := (Bool.or_eq_false_iff.mp hfalse).2
  have hl := (live_step hlive).1
  rcases List.mem_cons.mp hseen with he | ho
  · change v = e.point at he
    subst v
    by_cases hsk : e.result = .skipped
    · exact hskip hsk hv ht hl
    · simp [tried,hsk] at hfalse
  · exact hprev v hv ho ht hl

theorem coherent_step {P : Policy} {m : Point → ℝ} (hsmall : Small P m n)
    (x : Point) (s o : State n) (h : Step (paperRule P m) x s o) (hi : Coherent P s) :
    Coherent P o := by
  cases h with
  | skip h =>
    refine ⟨by simpa [selected] using hi.selected_eq, (valid_cons _ _).mpr ⟨by norm_num, hi.valid⟩,
      traced_cons P _ _ hi.traced ?_⟩
    intro _ hx ht hl
    obtain ⟨hg,p,hp⟩ := may_try P m hsmall s hi.selected_eq hi.valid x hx hl ht
    rcases h with hn | hn
    · exact hn hg
    · simp [hn] at hp
  | failure p hp =>
    exact ⟨by simpa [selected] using hi.selected_eq,(valid_cons _ _).mpr ⟨p.property, hi.valid⟩,
      traced_cons P _ _ hi.traced (by simp)⟩
  | success p hp hg =>
    exact ⟨by simp [selected,hi.selected_eq],(valid_cons _ _).mpr ⟨p.property, hi.valid⟩,
      traced_cons P _ _ hi.traced (by simp)⟩

theorem terminal_coherent (P : Policy) (m : Point → ℝ) (hsmall : Small P m n)
    (order : List Point) (o : State n) (h : Path (paperRule P m) order (initial n) o) :
    Coherent P o := by
  exact h.invariant ⟨rfl,by simp [initial,valid],by simp [Traced,initial]⟩
    (coherent_step hsmall)

theorem skipped_nonzero (P : Policy) (m : Point → ℝ) (hsmall : Small P m n)
    (order : List Point) (v : Point) (hv : v ∈ board n) (hv' : v ∈ order) (o : State n)
    (h : Path (paperRule P m) order (initial n) o) (ht : tried v o.history = false)
    (hw : (ledger P v o.history).weight ≠ 0) :
    (ledger P v o.history).phase = .retired ∨ (ledger P v o.history).phase = .cancelled := by
  have hi := terminal_coherent P m hsmall order o h
  have seen : v ∈ o.history.map Visit.point := by simp [h.history_points,initial,hv']
  have hn := hi.traced v hv seen ht
  cases hg : (ledger P v o.history).phase with
  | live => contradiction
  | dead => exact (hw (dead_zero P v _ hg)).elim
  | retired | cancelled => simp
  | finished => simp [finished_tried P v _ hg] at ht

theorem expect_le_of_support {A : Type} [DecidableEq A] (t : Tree A) (f g : A → ℝ)
    (h : ∀ a ∈ t.support id, f a ≤ g a) : t.expect f ≤ t.expect g := by
  induction t with
  | leaf a => exact h a (mem_singleton_self _)
  | trial p l r hl hr =>
    exact add_le_add (mul_le_mul_of_nonneg_left (hl (fun a ha => h a (mem_union_left _ ha)))
      (sub_nonneg.mpr p.property.2)) (mul_le_mul_of_nonneg_left
        (hr (fun a ha => h a (mem_union_right _ ha))) p.property.1)

noncomputable def phaseMass (P : Policy) (m : Point → ℝ) (s : State n) (q : Phase) : ℝ :=
  ∑ v ∈ board n, if (ledger P v s.history).phase = q then (ledger P v s.history).weight * m v else 0

/-- In the actual decreasing-radius sweep the only positive lost masses
are the weights frozen at retirement or at cancellation. -/
theorem paper_loss (P : Policy) (m : Point → ℝ) (hsmall : Small P m n) :
    (∑ v ∈ board n, m v) - (boardLaw (paperRule (n := n) P m) (radialOrder n)).mean ≤
      (scan (paperRule P m) (radialOrder n) (initial n)).expect
        (fun o => phaseMass P m o .retired) +
      (scan (paperRule P m) (radialOrder n) (initial n)).expect
        (fun o => phaseMass P m o .cancelled) := by
  classical
  rw [← Tree.expect_add]
  change _ - (boardLaw (compensatedRule _ _ _) _).mean ≤ _
  rw [compensated_retirement_loss _ _ _ _ (denominator P m)]
  apply expect_le_of_support
  intro o ho
  have hpath := path_of_support (paperRule P m) (radialOrder n) (initial n) o ho
  have hi := terminal_coherent P m hsmall _ _ hpath
  unfold phaseMass
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro v hv
  rw [weight_eq]
  have hnn := mul_nonneg (weight_nonneg P v _ hi.valid) (hsmall.2 v hv).1
  have hv' : v ∈ radialOrder n := (mem_radialOrder _ _).mpr (by simpa [board] using hv)
  by_cases ht : tried v o.history = true
  · simp only [ht,ite_true]
    exact add_nonneg (by split_ifs <;> positivity) (by split_ifs <;> positivity)
  · have hh : tried v o.history = false := Bool.eq_false_iff.mpr ht
    by_cases hw : (ledger P v o.history).weight = 0
    · simp [hh,hw]
    · rcases skipped_nonzero P m hsmall _ v hv hv' o hpath hh hw with he | he <;> simp [hh,he]

end Wavefront.JointScan.Paper
