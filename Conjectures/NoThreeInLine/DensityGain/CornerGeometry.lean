import Conjectures.NoThreeInLine.DensityGain.RayScaledCrossings
import Conjectures.NoThreeInLine.DensityGain.JumpScale

/-! Affine lower starts and signed crossing times for the four-vertex
certificate, in units of one tick on the integer board. -/
namespace Wavefront.CornerGeometry
open IntegerRay RayGeometry JumpScale Finset

noncomputable def startAt (r s : Bool) (N a : ℕ) (X Y : ℝ) : ℝ :=
  X + 2*N*((N:ℝ)*((IntegerRay.corner r:ℝ)-X) +
    ((if s then a+1 else a : ℕ):ℝ)*((IntegerRay.corner s:ℝ)-Y)) /
    ((N:ℝ)^2+((a:ℝ)+1)^2)

theorem startAt_le (r s : Bool) {N a : ℕ} {X Y m : ℝ} (hn : 0 < N)
    (hy : 0 ≤ Y) (hy' : Y ≤ M) (hm : 0 ≤ m)
    (hl : (a:ℝ)/N ≤ m) (hh : m ≤ ((a:ℝ)+1)/N) :
    max X (startAt r s N a X Y) ≤ X + Ray.entry X Y (IntegerRay.corner r) (IntegerRay.corner s) m := by
  have hN : (0:ℝ) < N := by exact_mod_cast hn
  have hlo := (div_le_iff₀ hN).mp hl
  have hhi := (le_div_iff₀ hN).mp hh
  let A := (IntegerRay.corner r : ℝ)-X + m*((IntegerRay.corner s:ℝ)-Y)
  let w := (N:ℝ)*((IntegerRay.corner r:ℝ)-X) +
    ((if s then a+1 else a : ℕ):ℝ)*((IntegerRay.corner s:ℝ)-Y)
  have hside : ((if s then a+1 else a : ℕ):ℝ)*((IntegerRay.corner s:ℝ)-Y) ≤
      m*N*((IntegerRay.corner s:ℝ)-Y) := by
    cases s
    · exact mul_le_mul_of_nonneg_right hlo (sub_nonneg.mpr hy')
    · simpa only [ite_true, Nat.cast_add, Nat.cast_one] using
        mul_le_mul_of_nonpos_right hhi (show (IntegerRay.corner true:ℝ)-Y ≤ 0 by simpa [IntegerRay.corner] using hy)
  have hw : w ≤ (N:ℝ)*max 0 A := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (le_max_right 0 A) hN.le)
    dsimp only [w,A]
    linarith
  have hden : (N:ℝ)^2*(1+m^2) ≤ (N:ℝ)^2+((a:ℝ)+1)^2 := by
    nlinarith [pow_le_pow_left₀ (mul_nonneg hm hN.le) hhi 2]
  unfold Ray.entry
  change max X (X + 2*N*w/_) ≤ X + 2*max 0 A/(1+m^2)
  refine max_le (le_add_of_nonneg_right (by have := le_max_left 0 A; positivity)) (add_le_add_right ?_ _)
  calc
    2*(N:ℝ)*w/((N:ℝ)^2+((a:ℝ)+1)^2) ≤ 2*N*((N:ℝ)*max 0 A)/((N:ℝ)^2*(1+m^2)) :=
      div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hw (by positivity)) (by positivity) hden
    _ = _ := by field_simp

noncomputable def crossAt (N a j : ℕ) (positive : Bool) (X Y : ℝ) : ℝ :=
  if positive then X + N*((j*Q:ℕ)-Y)/((a:ℝ)+1)
  else if a=0 then M else X + N*((j*Q:ℕ)-Y)/a

private theorem crossAt_lower {N a j : ℕ} {X Y m : ℝ}
    (hn : 0 < N) (hm : 0 < m) (hh : m ≤ ((a:ℝ)+1)/N) (hy : Y ≤ (j*Q:ℕ)) :
    crossAt N a j true X Y ≤ X + ((j*Q:ℕ)-Y)/m := by
  unfold crossAt
  simp only [ite_true]
  apply add_le_add_right
  rw [div_le_div_iff₀ (by positivity) hm]
  have h := (le_div_iff₀ (by exact_mod_cast hn : (0:ℝ)<N)).1 hh
  nlinarith only [mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hy)]

private theorem crossAt_upper {N a j : ℕ} {X Y m : ℝ}
    (hn : 0 < N) (ha : 0 < a) (hm : 0 < m) (hl : (a:ℝ)/N ≤ m) (hy : Y ≤ (j*Q:ℕ)) :
    X + ((j*Q:ℕ)-Y)/m ≤ crossAt N a j false X Y := by
  simp only [crossAt, Bool.false_eq_true, ite_false, ite_eq_right ha.ne']
  apply add_le_add_right
  rw [div_le_div_iff₀ hm (by exact_mod_cast ha : (0:ℝ)<a)]
  have h := (div_le_iff₀ (by exact_mod_cast hn : (0:ℝ)<N)).1 hl
  nlinarith only [mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hy)]

/-- In the initial row the fourth branch repeats the strip width. -/
noncomputable def proxyCut (N a i J j : ℕ) (pos : Bool) (X Y : ℝ) : ℝ :=
  if j ≤ J then (i*Q:ℕ) else crossAt N a j pos X Y

noncomputable def widthAt (r s : Bool) (N a i J j : ℕ) (pos : Bool) (X Y : ℝ) : ℝ :=
  let R : ℝ := ((i+1)*Q:ℕ)
  max 0 (min Q (min (R-X) (min (R-startAt r s N a X Y) (R-proxyCut N a i J j pos X Y))))

private theorem scaled_width (r s : Bool) (N a J j i : ℕ) (pos : Bool) (X Y : ℝ) :
    M * Ray.remainingWidth
      (max (max X (startAt r s N a X Y)/(M:ℝ)) ((i:ℝ)/6))
      (((i:ℝ)+1)/6) (proxyCut N a i J j pos X Y/(M:ℝ)) =
    widthAt r s N a i J j pos X Y := by
  have hedge (k : ℕ) : (k:ℝ)/6 = ((k*Q:ℕ):ℝ)/M := by
    rw [Nat.cast_mul]; norm_num [M,Q]; ring
  have he : ((i:ℝ)+1)/6 = (((i+1)*Q:ℕ):ℝ)/M := by simpa using hedge (i+1)
  rw [he,hedge]
  unfold Ray.remainingWidth widthAt
  simp only [max_div_div_right Mpos.le,min_div_div_right Mpos.le,← sub_div,
    ← max_sub_sub_left, ← min_sub_sub_left, sub_self]
  rw [← mul_div_assoc, mul_div_cancel_left₀ _ Mpos.ne']
  have hgap : (((i+1)*Q:ℕ):ℝ) - ((i*Q:ℕ):ℝ) = Q := by push_cast; ring
  rw [hgap]
  ac_rfl

/-- The reflected ray at an actual point is bounded by the signed sum of
the four-branch affine widths. The bin endpoints and reflected coordinates
are shared by every strip in the sum. -/
theorem ray_width_bound (r s : Bool) (x y m : ℝ) (N a J : ℕ)
    (hn : 0 < N) (hm : 0 < m) (hl : (a:ℝ)/N ≤ m) (hh : m ≤ ((a:ℝ)+1)/N)
    (hy : 0 ≤ (M:ℝ)*y) (hy' : (M:ℝ)*y ≤ M)
    (hj : (J:ℝ)/6 ≤ y) (hj' : ∀ j : ℕ, J < j → (M:ℝ)*y ≤ (j*Q:ℕ)) :
    10*(M:ℝ)*(∫ t in (0:ℝ)..1, rayValue r s x y m t) ≤
      ∑ i : Fin 6, ∑ j ∈ range 7, if J ≤ j then
        let c := jump r s i.val J j
        (c:ℝ)*widthAt r s N a i.val J j (decide (0 < c)) (M*x) (M*y) else 0 := by
  let X := (M:ℝ)*x
  let Y := (M:ℝ)*y
  let U := max X (startAt r s N a X Y)
  let q (i : Fin 6) (j : ℕ) :=
    proxyCut N a i.val J j (decide (0 < jump r s i.val J j)) X Y/(M:ℝ)
  have hstart : U/M ≤ x + Ray.entry x y (RayGeometry.corner r) (RayGeometry.corner s) m := by
    have h := startAt_le r s (X := X) hn hy hy' hm.le hl hh
    dsimp only [X,Y] at h
    rw [entry_dilate] at h
    apply (div_le_iff₀ Mpos).mpr
    apply h.trans_eq
    ring
  have bound := ray_le_signed r s x y m (U/M) J q hm hj hstart
  have cuts (i : Fin 6) (j : ℕ) (_ : j < 7) := by
    let L := max (U/(M:ℝ)) ((i:ℝ)/6)
    let R := ((i:ℝ)+1)/6
    let c := rowHeight r s i J j - previous (rowHeight r s i J) j
    show (0 < c → Ray.remainingWidth L R (cut x y m L J j) ≤ Ray.remainingWidth L R (q i j)) ∧
      (c < 0 → Ray.remainingWidth L R (q i j) ≤ Ray.remainingWidth L R (cut x y m L J j))
    have anti : Antitone (Ray.remainingWidth L R) :=
      fun z z' hz => sub_le_sub_left (min_le_min_left _ (max_le_max_left _ hz)) _
    by_cases hJ : j ≤ J
    · have hq : q i j = (i:ℝ)/6 := by
        simp only [q,proxyCut,ite_eq_left hJ,tick_dilate,mul_div_cancel_left₀ _ Mpos.ne']
      have hcut : cut x y m L J j = L := ite_eq_left hJ
      have hL : (i:ℝ)/6 ≤ L := le_max_right _ _
      simp [hq,hcut,Ray.remainingWidth,max_eq_left hL]
    · have hJ' : J < j := lt_of_not_ge hJ
      have hc : c = (jump r s i.val J j:ℝ) := row_delta_eq _ _ _ _ _ hJ'.le
      have hcut : cut x y m L J j = edge x y m j := ite_eq_right hJ
      have hq : q i j = crossAt N a j (decide (0 < jump r s i.val J j)) X Y / (M:ℝ) := by
        simp only [q,proxyCut,ite_eq_right hJ]
      rw [hcut,hq,hc]
      constructor
      · intro hp
        have hI : 0 < jump r s i.val J j := by exact_mod_cast hp
        rw [decide_eq_true hI]
        apply anti
        apply (div_le_iff₀ Mpos).mpr
        rw [mul_comm _ (M:ℝ), ← edge_dilate]
        exact crossAt_lower hn hm hh (hj' j hJ')
      · intro hn'
        have hI : ¬ 0 < jump r s i.val J j := by
          exact not_lt.mpr (by exact_mod_cast hn'.le)
        rw [decide_eq_false hI]
        by_cases ha : a = 0
        · subst a
          simp only [crossAt,Bool.false_eq_true,ite_false,ite_true,div_self Mpos.ne']
          have hR : R ≤ 1 := by
            have hi : (i:ℝ) ≤ 5 := by exact_mod_cast (show i.val ≤ 5 by omega)
            dsimp [R]; linarith
          unfold Ray.remainingWidth
          rw [min_eq_left (hR.trans (le_max_right L 1)),sub_self]
          exact sub_nonneg.mpr (min_le_left _ _)
        · apply anti
          apply (le_div_iff₀ Mpos).mpr
          rw [mul_comm _ (M:ℝ), ← edge_dilate]
          exact crossAt_upper hn (Nat.pos_of_ne_zero ha) hm hl (hj' j hJ')
  have hu := mul_le_mul_of_nonneg_left (bound cuts) Mpos.le
  rw [← mul_assoc, mul_comm (M:ℝ) 10] at hu
  apply hu.trans_eq
  unfold jumpUpper
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  by_cases hjj : J ≤ j
  · simp only [ite_eq_left hjj, row_delta_eq _ _ _ _ _ hjj]
    rw [mul_left_comm]
    exact congrArg (_ * ·) (scaled_width r s N a J j i _ X Y)
  · simp [ite_eq_right hjj,row_delta_eq_zero _ _ _ _ _ (lt_of_not_ge hjj)]

end Wavefront.CornerGeometry
