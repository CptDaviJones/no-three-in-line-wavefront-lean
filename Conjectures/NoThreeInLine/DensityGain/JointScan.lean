import Conjectures.NoThreeInLine.DensityGain.WavefrontProgress

/-! A finite joint law for a history-dependent Bernoulli sweep. Each
terminal history records all skips, failures and successes in reverse order,
together with the conditional inclusion probability at each visit. -/

namespace Wavefront.JointScan

open Finset

abbrev Point := ℕ × ℕ
abbrev Chance := {p : ℝ // 0 ≤ p ∧ p ≤ 1}

inductive Decision where
  | skipped | failure | success
  deriving DecidableEq

structure Visit where
  point : Point
  chance : ℝ
  result : Decision

structure State (n : ℕ) where
  history : List Visit
  sites : Finset Point
  legal : Legal n sites

def initial (n : ℕ) : State n := ⟨[], ∅, by simp [Legal]⟩

/-- A rule may reconstruct any adaptive state from the ordered history.
`none` skips the trial, including after a global stop. -/
abbrev Rule (n : ℕ) := State n → Point → Option Chance

inductive Tree (A : Type) where
  | leaf (v : A)
  | trial (p : Chance) (failure success : Tree A)

namespace Tree

noncomputable def expect {A : Type} : Tree A → (A → ℝ) → ℝ
  | .leaf s, f => f s
  | .trial p l r, f => (1-p.val)*l.expect f + p.val*r.expect f

def support {A B : Type} [DecidableEq B] (f : A → B) : Tree A → Finset B
  | .leaf s => {f s}
  | .trial _ l r => l.support f ∪ r.support f

theorem expect_const {A : Type} (t : Tree A) (c : ℝ) : t.expect (fun _ => c) = c := by
  induction t with
  | leaf => rfl
  | trial p l r hl hr => simp only [expect,hl,hr]; ring

theorem expect_nonneg {A : Type} (t : Tree A) {f : A → ℝ} (h : ∀ a, 0 ≤ f a) :
    0 ≤ t.expect f := by
  induction t with
  | leaf s => exact h s
  | trial p l r hl hr =>
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr p.property.2) hl) (mul_nonneg p.property.1 hr)

theorem expect_add {A : Type} (t : Tree A) (f g : A → ℝ) :
    t.expect (fun a => f a + g a) = t.expect f + t.expect g := by
  induction t with
  | leaf => rfl
  | trial p l r hl hr => simp only [expect,hl,hr]; ring

theorem expect_sum {A B : Type} (t : Tree A) (L : Finset B) (f : A → B → ℝ) :
    t.expect (fun a => ∑ i ∈ L, f a i) = ∑ i ∈ L, t.expect (fun a => f a i) := by
  induction t with
  | leaf => rfl
  | trial p l r hl hr => simp only [expect,hl,hr,Finset.mul_sum,Finset.sum_add_distrib]

theorem expect_scale {A : Type} (t : Tree A) (f : A → ℝ) (c : ℝ) :
    t.expect (fun a => f a*c) = t.expect f*c := by
  induction t with
  | leaf => rfl
  | trial p l r hl hr => simp only [expect,hl,hr]; ring

theorem expect_congr_support {A B : Type} [DecidableEq B] (t : Tree A)
    (m : A → B) (f g : B → ℝ) (h : ∀ s ∈ t.support m, f s = g s) :
    t.expect (fun a => f (m a)) = t.expect (fun a => g (m a)) := by
  induction t with
  | leaf s => exact h _ (mem_singleton_self _)
  | trial p l r hl hr =>
    rw [expect, expect, hl (fun s hs => h s (mem_union_left _ hs)),
      hr (fun s hs => h s (mem_union_right _ hs))]

theorem support_forall {A B : Type} [DecidableEq B] (t : Tree A) (m : A → B)
    {P : B → Prop} (hp : ∀ a, P (m a)) : ∀ b ∈ t.support m, P b := by
  induction t with
  | leaf s => simpa [support] using hp s
  | trial p l r hl hr =>
    intro b hb
    rcases mem_union.mp hb with hh | hh
    · exact hl b hh
    · exact hr b hh

/-- Marginalizing the path law over repeated terminal configurations
preserves expectations of all functions of the configuration. -/
theorem push_sum {A B : Type} [DecidableEq B] (t : Tree A) (m : A → B) (g : B → ℝ) :
    (∑ b ∈ t.support m, t.expect (fun a => if m a = b then 1 else 0)*g b) =
      t.expect (fun a => g (m a)) := by
  calc
    _ = ∑ b ∈ t.support m, t.expect (fun a => (if m a = b then 1 else 0)*g b) :=
      sum_congr rfl fun b _ => (expect_scale t _ _).symm
    _ = t.expect (fun a => ∑ b ∈ t.support m, (if m a = b then 1 else 0)*g b) :=
      (expect_sum t _ _).symm
    _ = _ := by
      apply expect_congr_support t m (fun s => ∑ b ∈ t.support m,
        (if s = b then 1 else 0)*g b) g
      intro s hs
      simp [ite_mul, hs]

end Tree

/-- Blocks both illegal insertions and repeated attempts to insert a site. -/
noncomputable def scan {n : ℕ} (rule : Rule n) : List Point → State n → Tree (State n)
  | [], s => .leaf s
  | x :: tail, s => by
    classical
    let skip := scan rule tail {s with history := ⟨x,0,.skipped⟩ :: s.history}
    exact if h : x ∉ s.sites ∧ Legal n (insert x s.sites) then
      match rule s x with
      | none => skip
      | some p => .trial p
          (scan rule tail {s with history := ⟨x,p.val,.failure⟩ :: s.history})
          (scan rule tail ⟨⟨x,p.val,.success⟩ :: s.history,insert x s.sites,h.2⟩)
    else skip

noncomputable def boardLaw {n : ℕ} (rule : Rule n) (order : List Point) : BoardLaw n :=
  let t := scan rule order (initial n)
  let m := State.sites (n := n)
  {support := t.support m
   prob := fun b => t.expect (fun a => if m a = b then 1 else 0)
   nonneg := fun b _ => t.expect_nonneg (fun a => by split_ifs <;> norm_num)
   normalized := by simpa [Tree.expect_const] using t.push_sum m (fun _ => 1)
   legal := t.support_forall m State.legal}

theorem law_mean {n : ℕ} (rule : Rule n) (order : List Point) :
    (boardLaw rule order).mean = (scan rule order (initial n)).expect (fun s => (s.sites.card:ℝ)) :=
  Tree.push_sum _ _ _

def board (n : ℕ) : Finset Point := (range n) ×ˢ (range n)

/-- Integer squared distance of the midpoint from (1,1), in units of 1/(2n). -/
def radiusKey (n : ℕ) (x : Point) : ℕ :=
  (2*n - (2*x.1+1))^2 + (2*n - (2*x.2+1))^2

noncomputable def radialOrder (n : ℕ) : List Point :=
  (board n).toList.mergeSort (fun a b => decide (radiusKey n b ≤ radiusKey n a))

theorem radialOrder_nodup (n : ℕ) : (radialOrder n).Nodup :=
  (List.mergeSort_perm _ _).nodup_iff.mpr (Finset.nodup_toList _)

theorem mem_radialOrder (n : ℕ) (x : Point) :
    x ∈ radialOrder n ↔ x.1 < n ∧ x.2 < n := by simp [radialOrder, board]

theorem radialOrder_sorted (n : ℕ) :
    (radialOrder n).Pairwise (fun a b => radiusKey n b ≤ radiusKey n a) := by
  have h := List.pairwise_mergeSort
    (le := fun (a b : Point) => decide (radiusKey n b ≤ radiusKey n a))
    (by
      intro a b c hab hbc
      simpa using le_trans (of_decide_eq_true hbc) (of_decide_eq_true hab))
    (by intro a b; simpa using le_total (radiusKey n b) (radiusKey n a))
    (board n).toList
  simpa [radialOrder] using h

noncomputable def marginal {n : ℕ} (L : BoardLaw n) (x : Point) : ℝ :=
  ∑ S ∈ L.support, L.prob S * (if x ∈ S then 1 else 0)

theorem marginal_as_expect {n : ℕ} (rule : Rule n) (order : List Point) (x : Point) :
    marginal (boardLaw rule order) x =
      (scan rule order (initial n)).expect (fun s => if x ∈ s.sites then 1 else 0) :=
  Tree.push_sum _ _ _

theorem sum_marginals {n : ℕ} (L : BoardLaw n) :
    ∑ x ∈ board n, marginal L x = L.mean := by
  unfold marginal BoardLaw.mean
  rw [sum_comm]
  apply sum_congr rfl
  intro S hS
  rw [← mul_sum]
  congr 1
  have hs : S ⊆ board n := fun x hx => by simpa [board] using (L.legal S hS).1 x hx
  simp [Finset.inter_eq_right.mpr hs]

noncomputable def deficit (target : Point → ℝ) (history : List Visit) : ℝ :=
  (history.map (fun v => target v.point - v.chance)).sum

/-- Exact compensator identity. A skipped point contributes its entire
target mass to the deficit and each other point contributes its target
minus its actual conditional probability of acceptance. -/
theorem scan_balance {n : ℕ} (rule : Rule n) (target : Point → ℝ)
    (order : List Point) (s : State n) :
    (scan rule order s).expect (fun o => (o.sites.card:ℝ) + deficit target o.history) =
      (s.sites.card:ℝ) + deficit target s.history + (order.map target).sum := by
  classical
  induction order generalizing s with
  | nil => simp [scan,Tree.expect]
  | cons x tail ih =>
    rw [scan]
    by_cases h : x ∉ s.sites ∧ Legal n (insert x s.sites)
    · rw [dite_eq_left h]
      cases hr : rule s x with
      | none => rw [ih]; simp [deficit]; ring
      | some p =>
        simp only [Tree.expect]
        rw [ih, ih]
        simp only [card_insert_of_notMem h.1, Nat.cast_add, Nat.cast_one,
          deficit, List.map_cons, List.sum_cons]
        ring
    · rw [dite_eq_right h]
      rw [ih]; simp [deficit]; ring

theorem mean_deficit {n : ℕ} (rule : Rule n) (target : Point → ℝ) (order : List Point) :
    (order.map target).sum - (boardLaw rule order).mean =
      (scan rule order (initial n)).expect (fun o => deficit target o.history) := by
  have h := scan_balance rule target order (initial n)
  rw [Tree.expect_add] at h
  rw [law_mean]
  simp only [initial, card_empty, Nat.cast_zero, deficit, List.map_nil, List.sum_nil, add_zero,
    zero_add] at h ⊢
  linarith

end Wavefront.JointScan
