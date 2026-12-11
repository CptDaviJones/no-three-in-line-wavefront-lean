import Conjectures.NoThreeInLine.DensityGain.JointScanLineFactor

/-! Primitive oriented directions for one or two pencils of determinant
lines. Coordinates and heights are those of the attempted point process. -/
namespace Wavefront.JointScan.Paper.Pencils

open Finset
open scoped Classical

def delta (v x : Point) : ℤ × ℤ := ((v.1:ℤ)-x.1,(v.2:ℤ)-x.2)
def stretch (v x : Point) := Int.gcd (delta v x).1 (delta v x).2
def prim (v x : Point) : ℤ × ℤ :=
  ((delta v x).1 / stretch v x,(delta v x).2 / stretch v x)
def magnitude (p : ℤ × ℤ) := max p.1.natAbs p.2.natAbs

theorem expand_x (v x : Point) : (prim v x).1 * stretch v x = (delta v x).1 :=
  Int.ediv_mul_cancel (Int.gcd_dvd_left _ _)

theorem expand_y (v x : Point) : (prim v x).2 * stretch v x = (delta v x).2 :=
  Int.ediv_mul_cancel (Int.gcd_dvd_right _ _)

theorem stretch_pos {v x : Point} (hx : v ≠ x) : 0 < stretch v x := by
  by_contra! h
  have hg : Int.gcd (delta v x).1 (delta v x).2 = 0 := by simpa [stretch] using h
  obtain ⟨h₁,h₂⟩ := Int.gcd_eq_zero_iff.mp hg
  exact hx (Prod.ext (by dsimp [delta] at h₁; omega) (by dsimp [delta] at h₂; omega))

theorem expand_magnitude (v x : Point) :
    magnitude (delta v x) = stretch v x * magnitude (prim v x) := by
  unfold magnitude
  rw [← expand_x v x,← expand_y v x,Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast,
    Nat.mul_comm _ (stretch v x),Nat.mul_comm _ (stretch v x),Nat.mul_max_mul_left]

theorem height_eq {v x : Point} (hx : v ≠ x) : lineHeight v x = magnitude (prim v x) := by
  change magnitude (delta v x) / stretch v x = _
  rw [expand_magnitude,Nat.mul_div_cancel_left _ (stretch_pos hx)]

theorem same_prim_col {v x y : Point} (h : prim v x = prim v y) : col v x y := by
  have he : (delta v x).1*(delta v y).2 = (delta v x).2*(delta v y).1 := by
    rw [←expand_x v x,←expand_y v x,←expand_x v y,←expand_y v y,h]
    ring
  unfold col
  dsimp [delta] at he
  linear_combination he

theorem prim_stretch_injective (v : Point) : Function.Injective (fun x => (prim v x,stretch v x)) := by
  intro x y he
  obtain ⟨hp,hg⟩ := Prod.mk.inj he
  have ex := expand_x v x
  have ey := expand_y v x
  rw [hp,hg,expand_x] at ex
  rw [hp,hg,expand_y] at ey
  exact Prod.ext (by dsimp [delta] at ex;omega) (by dsimp [delta] at ey;omega)

def side (h : ℕ) := Finset.Icc (-(h:ℤ)) (h:ℤ)
def square (h : ℕ) := side h ×ˢ side h
def boundary (h : ℕ) :=
  ({-(h:ℤ),(h:ℤ)} ×ˢ side h) ∪ (side h ×ˢ {-(h:ℤ),(h:ℤ)})

theorem side_card (h : ℕ) : (side h).card = 2*h+1 := by
  rw [side,Int.card_Icc]
  omega

theorem mem_square {u : ℤ × ℤ} {D : ℕ} (h : magnitude u ≤ D) : u ∈ square D := by
  change max u.1.natAbs u.2.natAbs ≤ D at h
  simp only [square,side,mem_product,mem_Icc]
  omega

theorem mem_boundary (u : ℤ × ℤ) : u ∈ boundary (magnitude u) := by
  let h := magnitude u
  have hb : u ∈ square h := mem_square (le_refl _)
  have he : u.1.natAbs = h ∨ u.2.natAbs = h := by dsimp [h,magnitude]; omega
  simp only [square,side,mem_product,mem_Icc] at hb
  change u ∈ boundary h
  simp only [boundary,side,mem_union,mem_product,mem_insert,mem_singleton,mem_Icc]
  omega

theorem boundary_card (h : ℕ) : (boundary h).card ≤ 4*(2*h+1) := by
  have hpair : ({-(h:ℤ),(h:ℤ)} : Finset ℤ).card ≤ 2 := by
    have := card_insert_le (-(h:ℤ)) ({(h:ℤ)} : Finset ℤ)
    simpa using this
  have h₁ := Nat.mul_le_mul_right (2*h+1) hpair
  have h₂ := Nat.mul_le_mul_left (2*h+1) hpair
  have hb := Finset.card_union_le ({-(h:ℤ),(h:ℤ)} ×ˢ side h) (side h ×ˢ {-(h:ℤ),(h:ℤ)})
  simp only [card_product,side_card] at hb
  exact hb.trans (by omega)

theorem common_injective {v w : Point} :
    Set.InjOn (fun x : Point => (prim v x,prim w x)) {x | ¬ col v w x} := by
  intro x hx y _ he
  by_contra hxy
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
  exact hx (col_of_same hxy (col_cycle (same_prim_col h₁)) (col_cycle (same_prim_col h₂))
    (by simp [col]))

theorem low_low_count (n D : ℕ) (v w : Point) :
    ((board n).filter (fun x => ¬ col v w x ∧ lineHeight v x ≤ D ∧ lineHeight w x ≤ D)).card
      ≤ (2*D+1)^4 := by
  let S := (board n).filter (fun x => ¬ col v w x ∧ lineHeight v x ≤ D ∧ lineHeight w x ≤ D)
  let f (x : Point) := (prim v x,prim w x)
  let T : Finset ((ℤ × ℤ) × (ℤ × ℤ)) := square D ×ˢ square D
  have maps : Set.MapsTo f S T := by
    intro x hx
    obtain ⟨hc,hl,hr⟩ := (mem_filter.mp hx).2
    have hv : v ≠ x := by rintro rfl; exact hc (by simp [col])
    have hw : w ≠ x := by rintro rfl; exact hc (by simp [col,mul_comm])
    change (prim v x,prim w x) ∈ (square D ×ˢ square D : Finset _) 
    exact mem_product.mpr ⟨mem_square ((height_eq hv).symm.trans_le hl),
      mem_square ((height_eq hw).symm.trans_le hr)⟩
  have inj : Set.InjOn f S := fun x hx y hy => common_injective (mem_filter.mp hx).2.1 (mem_filter.mp hy).2.1
  have hh := card_le_card_of_injOn f maps inj
  simpa only [T,square,card_product,side_card,pow_succ,pow_zero,one_mul,mul_assoc] using hh

theorem height_layer (n h : ℕ) (v : Point) (hv : v ∈ board n) (hh : 0 < h) :
    ((board n).filter (fun x => lineHeight v x = h)).card ≤ 12*n := by
  let S := (board n).filter (fun x => lineHeight v x = h)
  let T := boundary h ×ˢ Icc 1 (n/h)
  have maps : Set.MapsTo (fun x => (prim v x,stretch v x)) S T := by
    intro x hx
    obtain ⟨hx',he⟩ := mem_filter.mp hx
    have hn : v ≠ x := by rintro rfl; simp [lineHeight] at he; omega
    have hm := (height_eq hn).symm.trans he
    have hv' : v.1 < n ∧ v.2 < n := by simpa [board] using hv
    have hx'' : x.1 < n ∧ x.2 < n := by simpa [board] using hx'
    have hmag : magnitude (delta v x) ≤ n := by dsimp [magnitude,delta];omega
    rw [expand_magnitude,hm] at hmag
    exact mem_product.mpr ⟨hm ▸ mem_boundary (prim v x),
      mem_Icc.mpr ⟨stretch_pos hn,(Nat.le_div_iff_mul_le hh).2 hmag⟩⟩
  have hcount := card_le_card_of_injOn _ maps (prim_stretch_injective v).injOn
  change S.card ≤ 12*n
  apply hcount.trans
  change (boundary h ×ˢ Icc 1 (n/h)).card ≤ _
  rw [card_product,Nat.card_Icc]
  have hcard : (boundary h).card ≤ 12*h := (boundary_card h).trans (by omega)
  have hmul := Nat.mul_le_mul_right (n/h) hcard
  have hd := Nat.div_mul_le_self n h
  simpa only [Nat.succ_sub_one,Nat.mul_assoc,Nat.mul_comm h (n/h)] using
    hmul.trans (show 12*h*(n/h) ≤ 12*n by rw [Nat.mul_assoc,Nat.mul_comm h];omega)

end Wavefront.JointScan.Paper.Pencils
