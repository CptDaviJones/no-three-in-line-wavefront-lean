import Conjectures.NoThreeInLine.DensityGain.JointScanLemmaThree

namespace Wavefront.JointScan.Mixed

open Finset
open scoped Classical

noncomputable def witnessSites (n : ℕ) (u w i : Point) : Finset Point := by
  classical exact (board n).filter (fun j => j ≠ u ∧ j ≠ w ∧ j ≠ i ∧ Paper.col u i j)

noncomputable def choices (n H : ℕ) (u w i : Point) : Finset (Option Point) :=
  if Paper.lineHeight u i ≤ H then {none} else (witnessSites n u w i).image some

noncomputable def bit (X : Finset Point) : Option Point → ℝ
  | none => 1
  | some j => if j ∈ X then 1 else 0

noncomputable def witnesses (n H : ℕ) (u w i : Point) (X : Finset Point) : ℝ :=
  ∑ j ∈ choices n H u w i, bit X j

noncomputable def offLine (n : ℕ) (u w : Point) : Finset Point := by
  classical exact (board n).filter (fun i => ¬ Paper.col u w i)

noncomputable def witnessPoly (n H : ℕ) (u w : Point) (h : List Visit) (X : Finset Point) : ℝ :=
  ∑ i ∈ offLine n u w, chances i h * (witnesses n H u w i X * witnesses n H w u i X)

theorem selected_seen {x : Point} {h : List Visit} (hx : x ∈ Paper.selected h) :
    x ∈ h.map Visit.point := by
  induction h with
  | nil => simp [Paper.selected] at hx
  | cons e past ih =>
    by_cases he : e.result = .success
    · simp [Paper.selected,he] at hx
      rcases hx with rfl| hx
      · simp
      · exact List.mem_cons_of_mem _ (ih hx)
    · exact List.mem_cons_of_mem _ (ih (by simpa [Paper.selected,he] using hx))

theorem selected_subset_path {n : ℕ} {rule : Rule n} {order : List Point} {s o : State n}
    (path : Path rule order s o) : Paper.selected s.history ⊆ Paper.selected o.history := by
  induction path with
  | nil => exact fun _ h => h
  | cons step _ ih =>
    apply Subset.trans _ ih
    cases step <;> simp [Paper.selected]

theorem witnesses_nonneg (n H : ℕ) (u w i : Point) (X : Finset Point) :
    0 ≤ witnesses n H u w i X := by
  apply sum_nonneg
  intro j _
  cases j <;> simp [bit]; split <;> norm_num

private theorem witnesses_ge_one {n H : ℕ} {u w i : Point} {h : List Visit} {X : Finset Point}
    (hw : Paper.selected h ⊆ X) (hboard : Paper.selected h ⊆ board n)
    (hu : u ∉ h.map Visit.point) (hw' : w ∉ h.map Visit.point) (hi : tried i h = false)
    (hg : 0 < Paper.geom H u h i) : 1 ≤ witnesses n H u w i X := by
  classical
  by_cases hs : Paper.lineHeight u i ≤ H
  · simp [witnesses,choices,hs,bit]
  · have ho : Paper.occupied u i h := by
      by_contra hn
      simp [Paper.geom,hs,hn] at hg
    obtain ⟨j,hj,hcol⟩ := ho
    have mem : j ∈ witnessSites n u w i := by
      refine mem_filter.mpr ⟨hboard hj,?_,?_,?_,hcol⟩
      · rintro rfl; exact hu (selected_seen hj)
      · rintro rfl; exact hw' (selected_seen hj)
      · rintro rfl; have H := Paper.tried_of_mem_selected hj; simp [hi] at H
    have one : bit X (some j) = 1 := by simp [bit,hw hj]
    rw [←one]
    apply single_le_sum _ (show some j ∈ choices n H u w i by simp [choices,hs,mem])
    intro j _
    cases j <;> simp [bit]; split <;> norm_num

private theorem poly_cons (n H : ℕ) (u w : Point) (h : List Visit) (e : Visit) (X : Finset Point) :
    witnessPoly n H u w (e::h) X = witnessPoly n H u w h X +
      if e.point ∈ offLine n u w then e.chance*(witnesses n H u w e.point X * witnesses n H w u e.point X) else 0 := by
  classical
  unfold witnessPoly
  simp only [chances,List.map_cons,List.sum_cons,add_mul,sum_add_distrib,ite_mul,zero_mul]
  rw [sum_ite_eq']
  ring

/-- Each qualifying long direction has a distinct selected witness away
from both roots and the current trial. The terminal polynomial dominates
the actual off-line counter on every path of the stopped scan. -/
theorem witness_domination {n : ℕ} (P : Paper.Policy) (m : Point → ℝ)
    (small : Paper.Small P m n) (u w : Point) (order : List Point)
    (hboard : ∀ x ∈ order, x ∈ board n) (o : State n) (path : Path (Paper.paperRule P m) order (initial n) o) :
    Paper.pairTrace P u w o.history ≤ witnessPoly n P.H u w o.history (Paper.selected o.history) := by
  classical
  let X := Paper.selected o.history
  have run (order : List Point) (s z : State n) (p : Path (Paper.paperRule P m) order s z)
      (hx : ∀ x ∈ order, x ∈ board n) (hend : Paper.selected z.history ⊆ X)
      (coh : Paper.Coherent P s) (hinit : Paper.pairTrace P u w s.history ≤ witnessPoly n P.H u w s.history X) :
      Paper.pairTrace P u w z.history ≤ witnessPoly n P.H u w z.history X := by
    induction p with
    | nil => exact hinit
    | @cons x tail s s' z he rest ih =>
      apply ih (fun y hy => hx y (List.mem_cons_of_mem _ hy)) hend (Paper.coherent_step small x s s' he coh)
      have hbefore := (selected_subset_path (Path.cons he rest)).trans hend
      have hb : Paper.selected s.history ⊆ board n := by
        rw [←coh.selected_eq]
        intro y hy
        simpa [board] using s.legal.1 y hy
      have branch (p : Chance) (d : Decision) (hd : d ≠ .skipped) (hp : Paper.paperRule P m s x = some p) :
          Paper.pairTrace P u w (⟨x,p.val,d⟩::s.history) ≤
            witnessPoly n P.H u w (⟨x,p.val,d⟩::s.history) X := by
        rw [poly_cons,Paper.pairTrace]
        apply add_le_add hinit
        unfold Paper.pairIncrement
        split
        next hg =>
          obtain ⟨_,hc,hu,hw,_,_,hgu,hgw⟩ := hg
          have hx' : x ∈ offLine n u w := mem_filter.mpr ⟨hx x (List.mem_cons_self ..),hc⟩
          have ht := (compensatedRule_some (Paper.enabled P m) m (Paper.raw P) hp).1
          have h1 := witnesses_ge_one hbefore hb hu hw ht hgu
          have h2 := witnesses_ge_one hbefore hb hw hu ht hgw
          simp only [hx',ite_true]
          exact le_mul_of_one_le_right p.property.1 (one_le_mul_of_one_le_of_one_le h1 h2)
        next =>
          split
          · exact mul_nonneg p.property.1 (mul_nonneg (witnesses_nonneg ..) (witnesses_nonneg ..))
          · exact le_rfl
      cases he with
      | skip he => simpa [poly_cons,Paper.pairTrace,Paper.pairIncrement] using hinit
      | failure p hp => exact branch p .failure (by decide) hp
      | success p hp _ => exact branch p .success (by decide) hp
  exact run order (initial n) o path hboard (fun _ h => h)
    ⟨rfl,by simp [initial,Paper.valid],by simp [Paper.Traced,initial]⟩
    (by simp [initial,Paper.pairTrace,witnessPoly,chances])

end Wavefront.JointScan.Mixed

