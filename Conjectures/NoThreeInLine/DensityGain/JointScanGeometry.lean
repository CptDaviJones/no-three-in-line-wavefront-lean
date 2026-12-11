import Conjectures.NoThreeInLine.DensityGain.JointScanRetirement

namespace Wavefront.JointScan.Paper

open Finset

def col (a b c : Point) : Prop :=
  ((b.1 : ℤ)-a.1)*((c.2 : ℤ)-a.2) = ((b.2 : ℤ)-a.2)*((c.1 : ℤ)-a.1)

theorem col_swap {a b c : Point} (h : col a b c) : col a c b := by
  unfold col at *
  linear_combination -h

theorem col_cycle {a b c : Point} (h : col a b c) : col b c a := by
  unfold col at *
  linear_combination h

def selected : List Visit → Finset Point
  | [] => ∅
  | e :: past => if e.result = .success then insert e.point (selected past) else selected past

theorem tried_of_mem_selected {v : Point} {past : List Visit} (h : v ∈ selected past) :
    tried v past = true := by
  induction past with
  | nil => simp [selected] at h
  | cons e past ih =>
    by_cases he : e.result = .success
    · simp [selected,he] at h
      rcases h with rfl | h
      · simp [tried,he]
      · simp [tried,ih h]
    · simp [selected,he] at h
      simp [tried,ih h]

def blocks (S : Finset Point) (v : Point) : Prop :=
  ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ col v a b

theorem legal_insert {n : ℕ} {S : Finset Point} {v : Point} (hs : Legal n S)
    (hv : v.1 < n ∧ v.2 < n) (hb : ¬blocks S v) : Legal n (insert v S) := by
  constructor
  · intro a ha
    rcases mem_insert.mp ha with rfl | ha
    · exact hv
    · exact hs.1 _ ha
  · intro a ha b hb' c hc hab hac hbc he
    change col a b c at he
    by_cases h₁ : a = v
    · subst v
      exact hb ⟨b,(mem_insert.mp hb').resolve_left hab.symm,c,
        (mem_insert.mp hc).resolve_left hac.symm,hbc,he⟩
    have haS := (mem_insert.mp ha).resolve_left h₁
    by_cases h₂ : b = v
    · subst v
      exact hb ⟨c,(mem_insert.mp hc).resolve_left hbc.symm,a,haS,hac.symm,col_cycle he⟩
    have hbS := (mem_insert.mp hb').resolve_left h₂
    by_cases h₃ : c = v
    · subst v
      exact hb ⟨a,haS,b,hbS,hab,col_cycle (col_cycle he)⟩
    exact hs.2 _ haS _ hbS _ ((mem_insert.mp hc).resolve_left h₃) hab hac hbc he

def lineHeight (a b : Point) : ℕ :=
  let dx := ((a.1 : ℤ)-b.1).natAbs
  let dy := ((a.2 : ℤ)-b.2).natAbs
  max dx dy / dx.gcd dy

noncomputable def occupied (v x : Point) (past : List Visit) : Prop :=
  ∃ y ∈ selected past, col v x y

/-- Equation (3) uses one occupied earlier site on the join, or half
protection on an empty short line, or zero on an empty long line. -/
noncomputable def geom (H : ℕ) (v : Point) (past : List Visit) (x : Point) : ℝ := by
  classical
  exact if occupied v x past then 1 else if lineHeight v x ≤ H then 1/2 else 0

theorem geom_range (H : ℕ) (v : Point) (past : List Visit) (x : Point) :
    geom H v past x = 0 ∨ geom H v past x = 1/2 ∨ geom H v past x = 1 := by
  unfold geom
  split_ifs <;> simp

theorem geom_bounds (H : ℕ) (v : Point) (past : List Visit) (x : Point) :
    0 ≤ geom H v past x ∧ geom H v past x ≤ 1 := by
  rcases geom_range H v past x with h|h|h <;> rw [h] <;> norm_num

theorem occupied_of_new_block {v x : Point} {past : List Visit}
    (hi : blocks (insert x (selected past)) v) (hp : ¬blocks (selected past) v) :
    occupied v x past := by
  obtain ⟨a,ha,b,hb,hab,he⟩ := hi
  by_cases ha' : a = x
  · subst x
    exact ⟨b,(mem_insert.mp hb).resolve_left hab.symm,he⟩
  have haS := (mem_insert.mp ha).resolve_left ha'
  by_cases hb' : b = x
  · subst x
    exact ⟨a,haS,col_swap he⟩
  exact (hp ⟨_,haS,_,(mem_insert.mp hb).resolve_left hb',hab,he⟩).elim

end Wavefront.JointScan.Paper
