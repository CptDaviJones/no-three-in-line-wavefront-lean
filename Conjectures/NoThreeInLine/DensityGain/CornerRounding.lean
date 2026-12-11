import Conjectures.NoThreeInLine.DensityGain.CornerGeometry
import Conjectures.NoThreeInLine.DensityGain.CornerScore

/-! Outward integer rounding at the four vertices. Numerators of the
start calculation may have either sign. -/
namespace Wavefront.CornerGeometry
open IntegerRay CornerScore

theorem floor_le_div (n d : ℤ) (hd : 0 < d) : ((n/d:ℤ):ℝ) ≤ (n:ℝ)/d := by
  apply (le_div_iff₀ (by exact_mod_cast hd : (0:ℝ)<d)).2
  exact_mod_cast (Int.le_ediv_iff_mul_le hd).mp (le_rfl : n/d ≤ n/d)

theorem div_le_ceil (n d : ℤ) (hd : 0 < d) : (n:ℝ)/d ≤ (ceilDiv n d:ℝ) := by
  have h := floor_le_div (-n) d hd
  simp only [Int.cast_neg,neg_div] at h
  simp only [ceilDiv,Int.cast_neg]
  linarith

set_option maxHeartbeats 2000000 in
theorem start_rounding (b : IntegerRay.Box) (N a : ℕ) (axis : Fin 2) (r s : Bool)
    (z : Fin 4) (hn : 0 < N) :
    let p := setup b N a axis r s
    (p.down.get z:ℝ) ≤ startAt r s N a (p.xs.get z) (p.ys.get z) ∧
      startAt r s N a (p.xs.get z) (p.ys.get z) ≤ (p.up.get z:ℝ) := by
  let x := (coordinates b axis r s).1.get z
  let y := (coordinates b axis r s).2.get z
  let v : ℤ := 2 * N * ((N:ℤ)*((IntegerRay.corner r:ℤ)-x) +
    ((if s then a+1 else a : ℕ):ℤ)*((IntegerRay.corner s:ℤ)-y))
  let d : ℤ := N * (N:ℤ) + (a+1:ℤ)^2
  have hd : 0 < d := by dsimp [d]; positivity
  have he : startAt r s N a x y = (x:ℝ)+(v:ℝ)/d := by
    simp only [v,d,startAt,Int.cast_mul,Int.cast_add,Int.cast_ofNat,Int.cast_natCast,Int.cast_pow,
      Int.cast_sub,Int.cast_one]
    ring
  simp only [setup,Four.get_zip]
  change ((x+v/d:ℤ):ℝ) ≤ startAt r s N a x y ∧
    startAt r s N a x y ≤ ((x+ceilDiv v d:ℤ):ℝ)
  rw [he]
  constructor
  · rw [Int.cast_add x (v/d)]
    exact add_le_add_right (floor_le_div v d hd) _
  · rw [Int.cast_add x (ceilDiv v d)]
    exact add_le_add_right (div_le_ceil v d hd) _

theorem crossing_rounding (p : Setup) (N a j : ℕ) (z : Fin 4) :
    ((crossingVec p N a j true).get z : ℝ) ≤ crossAt N a j true (p.xs.get z) (p.ys.get z) ∧
    crossAt N a j false (p.xs.get z) (p.ys.get z) ≤ ((crossingVec p N a j false).get z : ℝ) := by
  let v : ℤ := (N:ℤ)*((j:ℤ)*Q-p.ys.get z)
  have hv : (v:ℝ) = (N:ℝ)*((j*Q:ℕ)- (p.ys.get z:ℝ)) := by push_cast [v]; rfl
  constructor
  · simp only [crossingVec,ite_true,Four.get_zip,Four.get_map,Int.cast_add,crossAt]
    apply add_le_add_right
    have h := floor_le_div v ((a:ℤ)+1) (by positivity)
    simpa only [hv,Int.cast_add,Int.cast_natCast,Int.cast_one] using h
  · by_cases ha : a = 0
    · subst a
      simp [crossAt,crossingVec,Four.get_fill]
    · simp only [crossingVec,Bool.false_eq_true,ite_false,ite_eq_right ha,Four.get_zip,Four.get_map,
        Int.cast_add,crossAt]
      apply add_le_add_right
      have h := div_le_ceil v a (by exact_mod_cast Nat.pos_of_ne_zero ha)
      simpa only [hv,Int.cast_natCast] using h

end Wavefront.CornerGeometry
