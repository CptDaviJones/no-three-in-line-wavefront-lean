import Conjectures.NoThreeInLine.DensityGain.RayScaledCrossings
import Conjectures.NoThreeInLine.DensityGain.JumpScale

/-! End-to-end bound of the reflected positive ray by the integer
appendix calculation, in the coordinates of the unit square. -/

open MeasureTheory
namespace Wavefront.RayGeometry

open IntegerRay JumpScale

/-- x and y are already in the reflected coordinate frame. The integer
box must fit in one base row, as do all dyadic subboxes of the array. -/
theorem single_ray_bound (B : IntegerRay.Box) (N a : ℕ) (r s : Bool) (x y m : ℝ)
    (hN : 0 < N) (hm : 0 < m) (hmlo : (a:ℝ)/N ≤ m) (hmhi : m ≤ ((a:ℝ)+1)/N)
    (hboard : reflect s B.y B.width + B.width ≤ M)
    (halign : reflect s B.y B.width + B.width ≤ (reflect s B.y B.width / Q + 1)*Q)
    (hx : (reflect r B.x B.width : ℝ) ≤ M*x)
    (hxd : (M:ℝ)*x ≤ (reflect r B.x B.width : ℝ) + B.width)
    (hy : (reflect s B.y B.width : ℝ) ≤ M*y)
    (hyd : (M:ℝ)*y ≤ (reflect s B.y B.width : ℝ) + B.width) :
    (∫ t in (0:ℝ)..1, rayValue r s x y m t) ≤ (ray B N a r s : ℝ) / (10*M) := by
  let X := reflect r B.x B.width
  let Y := reflect s B.y B.width
  let U := integerStart B N a r s
  let J := Y/Q
  have hstart : (U:ℝ)/M ≤ x + Ray.entry x y (corner r) (corner s) m :=
    start_unit r s hN hboard hx hxd hyd hmlo hmhi
  have hrow : (J:ℝ)/6 ≤ y := first_row_le hy
  have upper := ray_le_signed r s x y m ((U:ℝ)/M) J (integerCut B N a r s) hm hrow hstart
  have rounding (i : Fin 6) (j : ℕ) (_hj : j < 7) :
      let L := max ((U:ℝ)/M) ((i:ℝ)/6)
      let R := ((i:ℝ)+1)/6
      let δ := rowHeight r s i J j - previous (rowHeight r s i J) j
      let W := Ray.remainingWidth L R (cut x y m L J j)
      let V := Ray.remainingWidth L R (integerCut B N a r s i j)
      (0 < δ → W ≤ V) ∧ (δ < 0 → V ≤ W) := by
    intro L R δ W V
    rcases lt_trichotomy j J with hbelow | hfirst | habove
    · have hzero : δ = 0 := row_delta_eq_zero _ _ _ _ _ hbelow
      simp [hzero]
    · subst j
      have hcut : (integerCut B N a r s i J) = L := by
        change ((crossing X Y B.width N a J (max U (i.val*Q)) (jump r s i J J) : ℕ):ℝ)/M = _
        rw [crossing, ite_eq_left (show J = Y/Q from rfl), normalized_left]
      have hWV : W=V := by dsimp only [W,V]; rw [hcut]; simp only [cut, le_refl, ite_true]
      simp only [hWV, le_refl, implies_true, and_self]
    · have hedge : Y+B.width ≤ j*Q := halign.trans (Nat.mul_le_mul_right Q habove)
      have hδ : δ = (jump r s i J j : ℝ) := row_delta_eq _ _ _ _ _ habove.le
      have hR : R ≤ 1 := by
        have hi : (i:ℝ) ≤ 5 := by exact_mod_cast (show i.val ≤ 5 by omega)
        dsimp only [R]; linarith
      have h := later_cut_comparison (L₀ := max U (i.val*Q)) (jump := jump r s i J j)
        (L := L) hN hm habove hedge hx hxd hy hyd hmlo hmhi hR
      have hc : cut x y m L J j = edge x y m j := ite_eq_right (not_le.mpr habove)
      constructor
      · intro hp
        dsimp only [W, V]
        rw [hc]
        apply h.1
        rw [hδ] at hp
        exact_mod_cast hp
      · intro hn
        dsimp only [W, V]
        rw [hc]
        apply h.2
        rw [hδ] at hn
        exact_mod_cast hn
  have hu := upper rounding
  have hs := mul_le_mul_of_nonneg_left hu Mpos.le
  have he := jumpUpper_eq_ray B N a r s
  change (M:ℝ)*jumpUpper r s ((U:ℝ)/M) J (integerCut B N a r s) = _ at he
  rw [he] at hs
  apply (le_div_iff₀ (mul_pos (by norm_num) Mpos)).mpr
  apply le_trans _ hs
  exact le_of_eq (by ring)

end Wavefront.RayGeometry
