import Conjectures.NoThreeInLine.DensityGain.PencilOverlap
import Conjectures.NoThreeInLine.DensityGain.JointScanLineMass

/-! Old witness labels on either orientation of a join give at most twice
their number of exceptional primitive directions. -/
namespace Wavefront.JointScan.Paper.Pencils

open Finset
open scoped Classical

def reverseDir (u : ℤ × ℤ) : ℤ × ℤ := (-u.1,-u.2)
def oldDirs (v : Point) (A : Finset Point) : Finset (ℤ × ℤ) :=
  A.image (prim v) ∪ A.image (fun a => reverseDir (prim v a))

theorem oldDirs_card (v : Point) (A : Finset Point) : (oldDirs v A).card ≤ 2*A.card := by
  have h := card_union_le (A.image (prim v)) (A.image (fun a => reverseDir (prim v a)))
  exact h.trans ((Nat.add_le_add card_image_le card_image_le).trans (by omega))

private theorem coprime_prim {v x : Point} (hn : v ≠ x) :
    Int.gcd (prim v x).1 (prim v x).2 = 1 :=
  Int.gcd_ediv_gcd_ediv_gcd (stretch_pos hn)

theorem prim_col_or_reverse {v a x : Point} (ha : v ≠ a) (hx : v ≠ x) (h : col v a x) :
    prim v x = prim v a ∨ prim v x = reverseDir (prim v a) := by
  let u := prim v a
  let w := prim v x
  have hh : (delta v a).1*(delta v x).2 = (delta v a).2*(delta v x).1 := by
    unfold col at h
    dsimp [delta]
    linear_combination h
  rw [←expand_x v a,←expand_y v a,←expand_x v x,←expand_y v x] at hh
  have ha' : (stretch v a : ℤ) ≠ 0 := by exact_mod_cast (stretch_pos ha).ne'
  have hx' : (stretch v x : ℤ) ≠ 0 := by exact_mod_cast (stretch_pos hx).ne'
  have det : u.1*w.2 = u.2*w.1 := by
    apply mul_right_cancel₀ (mul_ne_zero ha' hx')
    dsimp only [u,w]
    linear_combination hh
  obtain ⟨r,s,hrs⟩ := Int.isCoprime_iff_gcd_eq_one.mpr (coprime_prim ha)
  change r*u.1+s*u.2=1 at hrs
  let d := r*w.1+s*w.2
  have ex : d*u.1 = w.1 := by dsimp [d]; linear_combination w.1*hrs+s*det
  have ey : d*u.2 = w.2 := by dsimp [d]; linear_combination w.2*hrs-r*det
  have hw : Int.gcd w.1 w.2 = 1 := coprime_prim hx
  rw [←ex,←ey,Int.gcd_mul_left,show Int.gcd u.1 u.2 = 1 from coprime_prim ha,mul_one] at hw
  have hs : d = 1 ∨ d = -1 := by omega
  rcases hs with e|e
  · rw [e,one_mul] at ex ey
    exact Or.inl (Prod.ext ex.symm ey.symm)
  · rw [e,neg_one_mul] at ex ey
    exact Or.inr (Prod.ext ex.symm ey.symm)

theorem oldDirs_of_col {v a x : Point} {A : Finset Point} (hx : v ≠ x) (ha : v ≠ a)
    (haA : a ∈ A) (hc : col v x a) : prim v x ∈ oldDirs v A := by
  rcases prim_col_or_reverse ha hx (col_swap hc) with h|h
  · exact mem_union_left _ (h ▸ mem_image_of_mem (prim v) haA)
  · exact mem_union_right _ (h ▸ mem_image_of_mem (fun a => reverseDir (prim v a)) haA)

def oldJoin (v x : Point) (A : Finset Point) : Prop :=
  ∃ a ∈ A, v ≠ a ∧ col v x a

theorem hit_charge {v x : Point} {A : Finset Point} (hx : v ≠ x) (h : oldJoin v x A) :
    charge (oldDirs v A) v x = 1 := by
  obtain ⟨a,ha,hn,hc⟩ := h
  exact ite_eq_left (oldDirs_of_col hx hn ha hc)

theorem invHeight_le_charge (v x : Point) (V : Finset (ℤ × ℤ)) :
    invHeight v x ≤ charge V v x := by
  unfold charge
  split
  · simpa [charge] using (charge_bounds ∅ v x).2
  · rfl

theorem line_price (k : ℕ) (hk : 0 < k) (v x : Point) (hv : v ∈ board (6*k)) (hx : x ∈ board (6*k))
    (hn : v ≠ x) (A : Finset Point) :
    (if oldJoin v x A then (1:ℝ) else lineMass (6*k) (SweepApplication.weight k) v x)
      ≤ (31/5)*charge (oldDirs v A) v x := by
  by_cases ho : oldJoin v x A
  · rw [ite_eq_left ho,hit_charge hn ho]
    norm_num
  · rw [ite_eq_right ho]
    apply (SweepApplication.line_mass_height k hk v x hv hx hn).trans
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (invHeight_le_charge v x _) (by norm_num)

end Wavefront.JointScan.Paper.Pencils
