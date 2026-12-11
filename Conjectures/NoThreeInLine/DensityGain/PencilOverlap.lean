import Conjectures.NoThreeInLine.DensityGain.PencilCounts

/-! Reciprocal line heights, with a finite set of exceptional oriented
directions charged at unit cost. -/
namespace Wavefront.JointScan.Paper.Pencils

open Finset
open scoped Classical

noncomputable def invHeight (v x : Point) : ℝ := ((lineHeight v x : ℕ):ℝ)⁻¹
noncomputable def charge (V : Finset (ℤ × ℤ)) (v x : Point) : ℝ :=
  if prim v x ∈ V then 1 else invHeight v x

def low (V : Finset (ℤ × ℤ)) (v x : Point) (D : ℕ) : Prop :=
  prim v x ∈ V ∨ lineHeight v x ≤ D

theorem height_le_board {n : ℕ} (v x : Point) (hv : v ∈ board n) (hx : x ∈ board n) :
    lineHeight v x ≤ n := by
  have hv' : v.1 < n ∧ v.2 < n := by simpa [board] using hv
  have hx' : x.1 < n ∧ x.2 < n := by simpa [board] using hx
  apply (Nat.div_le_self _ _).trans
  omega

theorem sum_invHeight (n : ℕ) (v : Point) (hv : v ∈ board n) :
    ∑ x ∈ board n, invHeight v x ≤ 12*(n:ℝ)*(harmonic n:ℝ) := by
  let H := Icc 1 n
  have remove : ∑ x ∈ (board n).filter (fun x => lineHeight v x ∈ H), invHeight v x =
      ∑ x ∈ board n, invHeight v x := by
    apply sum_subset (filter_subset _ _)
    intro x hx hh
    have hn := height_le_board v x hv hx
    simp only [mem_filter,hx,true_and,H,mem_Icc] at hh
    have hzero : lineHeight v x = 0 := by omega
    simp [invHeight,hzero]
  rw [← remove,← sum_fiberwise_eq_sum_filter (board n) H]
  have hsum (h : ℕ) (hh : h ∈ H) :
      ∑ x ∈ (board n).filter (fun x => lineHeight v x = h), invHeight v x ≤ 12*(n:ℝ)*(h:ℝ)⁻¹ := by
    let F := (board n).filter (fun x => lineHeight v x = h)
    have he : ∑ x ∈ F, invHeight v x = ∑ _x ∈ F, (h:ℝ)⁻¹ :=
      sum_congr rfl (fun x hx => by rw [invHeight,(mem_filter.mp hx).2])
    change (∑ x ∈ F, invHeight v x) ≤ _
    rw [he,sum_const,nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact_mod_cast height_layer n h v hv (mem_Icc.mp hh).1
  apply (sum_le_sum hsum).trans_eq
  rw [← mul_sum,harmonic_eq_sum_Icc]
  push_cast
  rfl

theorem stretch_le_board {n : ℕ} (v x : Point) (hv : v ∈ board n) (hx : x ∈ board n) :
    stretch v x ≤ n := by
  have hv' : v.1 < n ∧ v.2 < n := by simpa [board] using hv
  have hx' : x.1 < n ∧ x.2 < n := by simpa [board] using hx
  change (((v.1:ℤ)-x.1).natAbs).gcd (((v.2:ℤ)-x.2).natAbs) ≤ n
  by_cases h : (((v.1:ℤ)-x.1).natAbs) = 0
  · rw [h,Nat.gcd_zero_left]; omega
  · exact (Nat.gcd_le_left _ (Nat.pos_of_ne_zero h)).trans (by omega)

theorem exceptional_count (n : ℕ) (v : Point) (hv : v ∈ board n) (V : Finset (ℤ × ℤ)) :
    ((board n).filter (fun x => prim v x ∈ V)).card ≤ V.card*(n+1) := by
  let A := (board n).filter (fun x => prim v x ∈ V)
  let T := V ×ˢ range (n+1)
  have maps : Set.MapsTo (fun x => (prim v x,stretch v x)) A T := by
    intro x hx
    obtain ⟨hb,hk⟩ := mem_filter.mp hx
    exact mem_product.mpr ⟨hk,mem_range.mpr (Nat.lt_succ_of_le (stretch_le_board v x hv hb))⟩
  simpa only [T,card_product,card_range] using
    card_le_card_of_injOn _ maps (prim_stretch_injective v).injOn

theorem charge_bounds (V : Finset (ℤ × ℤ)) (v x : Point) :
    0 ≤ charge V v x ∧ charge V v x ≤ 1 := by
  unfold charge invHeight
  split
  · norm_num
  · by_cases h : lineHeight v x = 0
    · simp [h]
    · have h₁ : 1 ≤ (lineHeight v x:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
      exact ⟨by positivity, inv_le_one_of_one_le₀ h₁⟩

theorem charge_sum (n : ℕ) (v : Point) (hv : v ∈ board n) (V : Finset (ℤ × ℤ)) :
    ∑ x ∈ board n, charge V v x ≤ 12*(n:ℝ)*(harmonic n:ℝ) + V.card*((n:ℝ)+1) := by
  have h₁ (x : Point) : charge V v x ≤ invHeight v x + (if prim v x ∈ V then (1:ℝ) else 0) := by
    unfold charge
    split_ifs
    · have : 0 ≤ invHeight v x := by unfold invHeight; positivity
      linarith
    · simp
  apply (sum_le_sum (fun x _ => h₁ x)).trans
  rw [sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact add_le_add (sum_invHeight n v hv) (by exact_mod_cast exceptional_count n v hv V)

theorem exceptional_low_count (n D : ℕ) (v w : Point) (V W : Finset (ℤ × ℤ)) :
    ((board n).filter (fun x => ¬ col v w x ∧ low V v x D ∧ low W w x D)).card
      ≤ ((2*D+1)^2+V.card)*((2*D+1)^2+W.card) := by
  let S := (board n).filter (fun x => ¬ col v w x ∧ low V v x D ∧ low W w x D)
  let T := (square D ∪ V) ×ˢ (square D ∪ W)
  let f (x : Point) := (prim v x,prim w x)
  have hm (u x : Point) (E : Finset (ℤ × ℤ)) (hne : u ≠ x) (h : low E u x D) :
      prim u x ∈ square D ∪ E := by
    rcases h with he|hg
    · exact mem_union.mpr (Or.inr he)
    · exact mem_union.mpr (Or.inl (mem_square ((height_eq hne).symm.trans_le hg)))
  have maps : Set.MapsTo f S T := by
    intro x hx
    obtain ⟨h,hv,hw⟩ := (mem_filter.mp hx).2
    exact mem_product.mpr ⟨hm _ _ _ (by rintro rfl; exact h (by simp [col])) hv,
      hm _ _ _ (by rintro rfl; exact h (by simp [col,mul_comm])) hw⟩
  have inj : Set.InjOn f S := fun x hx y hy => common_injective (mem_filter.mp hx).2.1 (mem_filter.mp hy).2.1
  apply (card_le_card_of_injOn f maps inj).trans
  simp only [T,card_product]
  have cardU (E : Finset (ℤ × ℤ)) : (square D ∪ E).card ≤ (2*D+1)^2+E.card := by
    simpa only [square,card_product,side_card,pow_two] using card_union_le (square D) E
  exact Nat.mul_le_mul (cardU V) (cardU W)

noncomputable def offLine (n : ℕ) (v w : Point) := (board n).filter (fun x => ¬ col v w x)

theorem overlap (n D : ℕ) (hD : 0 < D) (v w : Point) (hv : v ∈ board n) (hw : w ∈ board n)
    (V W : Finset (ℤ × ℤ)) :
    ∑ x ∈ offLine n v w, charge V v x * charge W w x ≤
      (((2*D+1)^2+V.card)*((2*D+1)^2+W.card):ℕ) +
        (24*(n:ℝ)*(harmonic n:ℝ)+(V.card+W.card:ℕ)*((n:ℝ)+1))/D := by
  let S := offLine n v w
  let good := fun x => low V v x D ∧ low W w x D
  have bound (u x : Point) (E : Finset (ℤ × ℤ)) (hh : ¬ low E u x D) :
      charge E u x ≤ (D:ℝ)⁻¹ := by
    have he : prim u x ∉ E := fun h => hh (Or.inl h)
    have hf : D ≤ lineHeight u x := le_of_lt (lt_of_not_ge (fun h => hh (Or.inr h)))
    simp only [charge,ite_eq_right he,invHeight]
    exact inv_anti₀ (by exact_mod_cast hD) (by exact_mod_cast hf)
  have single (x : Point) : charge V v x * charge W w x ≤
      (if good x then (1:ℝ) else 0) + (charge V v x + charge W w x)/D := by
    obtain ⟨hv₀,hv₁⟩ := charge_bounds V v x
    obtain ⟨hw₀,hw₁⟩ := charge_bounds W w x
    by_cases h : good x
    · rw [ite_eq_left h]
      have hcap := mul_le_mul hv₁ hw₁ hw₀ (zero_le_one' ℝ)
      have hpos : 0 ≤ (charge V v x+charge W w x)/D := by positivity
      linarith
    · rw [ite_eq_right h,zero_add,div_eq_mul_inv,add_mul]
      have hd : 0 ≤ (D:ℝ)⁻¹ := by positivity
      by_cases hl : low V v x D
      · exact (mul_le_mul_of_nonneg_left (bound w x W (fun q => h ⟨hl,q⟩)) hv₀).trans
          (le_add_of_nonneg_right (mul_nonneg hw₀ hd))
      · rw [mul_comm (charge V v x)]
        exact (mul_le_mul_of_nonneg_left (bound v x V hl) hw₀).trans
          (le_add_of_nonneg_left (mul_nonneg hv₀ hd))
  apply (sum_le_sum (s:=S) (fun x _ => single x)).trans
  rw [sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul,mul_one,← sum_div,sum_add_distrib]
  apply add_le_add
  · have eq : S.filter good = (board n).filter (fun x => ¬ col v w x ∧ low V v x D ∧ low W w x D) := by
      ext x
      simp [S,offLine,good,and_assoc]
    rw [eq]
    exact_mod_cast exceptional_low_count n D v w V W
  · apply div_le_div_of_nonneg_right _ (by positivity)
    have mono (u : Point) (E : Finset (ℤ × ℤ)) :
        ∑ x ∈ S, charge E u x ≤ ∑ x ∈ board n, charge E u x :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun x _ _ => (charge_bounds E u x).1)
    have h₁ := (mono v V).trans (charge_sum n v hv V)
    have h₂ := (mono w W).trans (charge_sum n w hw W)
    push_cast
    linarith

end Wavefront.JointScan.Paper.Pencils
