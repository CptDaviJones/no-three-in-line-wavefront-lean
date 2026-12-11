import Conjectures.NoThreeInLine.DensityGain.RayJumpSum
import Conjectures.NoThreeInLine.DensityGain.RoundRay

/-! Unit-coordinate versions of the integer crossing bounds for the
positive ray. -/

open Wavefront.IntegerRay
namespace Wavefront.RayGeometry

theorem Mpos : (0 : ℝ) < M := by norm_num [IntegerRay.M, Q]

theorem tick_dilate (j : ℕ) : ((j*Q : ℕ):ℝ) = M*((j:ℝ)/6) := by
  rw [Nat.cast_mul]
  norm_num [IntegerRay.M, Q]
  ring

private theorem corner_dilate (r : Bool) : (IntegerRay.corner r : ℝ) = M*corner r := by
  cases r <;> simp [IntegerRay.corner, corner]

theorem entry_dilate (r s : Bool) (x y m : ℝ) :
    Ray.entry (M*x) (M*y) (IntegerRay.corner r) (IntegerRay.corner s) m =
      M*Ray.entry x y (corner r) (corner s) m := by
  rw [corner_dilate,corner_dilate]
  unfold Ray.entry
  set A := corner r - x + m*(corner s - y)
  have eq : (M*(corner r) - M*x) + m*(M*(corner s) - M*y) = M*A := by dsimp [A]; ring
  rw [eq, show max (0:ℝ) (M*A) = M*max 0 A by
    rw [mul_max_of_nonneg _ _ Mpos.le, mul_zero]]
  ring

theorem start_unit {X Y d N a : ℕ} (r s : Bool) {x y m : ℝ} (hN : 0 < N)
    (hboard : Y+d ≤ M) (hx : (X:ℝ) ≤ M*x) (hxd : (M:ℝ)*x ≤ X+d)
    (hyd : (M:ℝ)*y ≤ Y+d) (hl : (a:ℝ)/N ≤ m) (hh : m ≤ ((a:ℝ)+1)/N) :
    (start X Y d N a r s : ℝ)/M ≤ x + Ray.entry x y (corner r) (corner s) m := by
  have h := Rounding.start_le_exit r s hN hboard hx hxd hyd hl hh
  rw [entry_dilate] at h
  apply (div_le_iff₀ Mpos).mpr
  apply h.trans_eq
  ring

theorem edge_dilate (x y m : ℝ) (j : ℕ) :
    M*x + (((j*Q:ℕ):ℝ) - M*y)/m = M*edge x y m j := by
  rw [tick_dilate]
  unfold edge
  ring

theorem first_row_le {Y : ℕ} {y : ℝ} (hy : (Y:ℝ) ≤ M*y) :
    ((Y/Q : ℕ):ℝ)/6 ≤ y := by
  have h : (((Y/Q)*Q:ℕ):ℝ) ≤ Y := by exact_mod_cast Nat.div_mul_le_self Y Q
  rw [tick_dilate] at h
  exact (le_of_mul_le_mul_left (h.trans hy) Mpos)

theorem normalized_left (startX i : ℕ) :
    ((max startX (i*Q):ℕ):ℝ)/M = max ((startX:ℝ)/M) ((i:ℝ)/6) := by
  rw [Nat.cast_max, ← max_div_div_right Mpos.le, tick_dilate, mul_div_cancel_left₀ _ Mpos.ne']

private theorem width_antitone (L R : ℝ) : Antitone (Ray.remainingWidth L R) := by
  intro a b hab
  exact sub_le_sub_left (min_le_min_left _ (max_le_max_left _ hab)) _

/-- Above the initial row, the signed crossing used by the integer algorithm
gives the correct one-sided bound on the clipped tail length, including the
first slope bin where the upper crossing uses the board edge. -/
theorem later_cut_comparison {X Y d N a j L₀ : ℕ} {jump : ℤ} {x y m L R : ℝ}
    (hN : 0 < N) (hm : 0 < m) (hJ : Y/Q < j) (hedge : Y+d ≤ j*Q)
    (hx : (X:ℝ) ≤ M*x) (hxd : (M:ℝ)*x ≤ X+d)
    (hy : (Y:ℝ) ≤ M*y) (hyd : (M:ℝ)*y ≤ Y+d)
    (hlo : (a:ℝ)/N ≤ m) (hhi : m ≤ ((a:ℝ)+1)/N) (hR : R ≤ 1) :
    (0 < jump → Ray.remainingWidth L R (edge x y m j) ≤
      Ray.remainingWidth L R ((crossing X Y d N a j L₀ jump : ℝ)/M)) ∧
    (jump < 0 → Ray.remainingWidth L R ((crossing X Y d N a j L₀ jump : ℝ)/M) ≤
      Ray.remainingWidth L R (edge x y m j)) := by
  constructor
  · intro hp
    apply width_antitone
    apply (div_le_iff₀ Mpos).mpr
    rw [mul_comm _ (M:ℝ), ← edge_dilate]
    exact Rounding.crossing_le hJ.ne' hp hedge hN hx hyd hm hhi
  · intro hn
    by_cases hz : a = 0
    · subst a
      simp only [crossing, ite_eq_right hJ.ne', ite_eq_right (not_lt.mpr hn.le), ite_true,
        div_self Mpos.ne']
      unfold Ray.remainingWidth
      have h : min R (max L 1) = R := min_eq_left (hR.trans (le_max_right _ _))
      rw [h, sub_self]
      exact sub_nonneg.mpr (min_le_left _ _)
    · apply width_antitone
      apply (le_div_iff₀ Mpos).mpr
      rw [mul_comm _ (M:ℝ), ← edge_dilate]
      have htop : (M:ℝ)*y ≤ ((j*Q:ℕ):ℝ) := hyd.trans (by exact_mod_cast hedge)
      exact Rounding.crossing_ge hJ.ne' hn.le (by omega) (Nat.pos_of_ne_zero hz) hN hxd hy htop hlo

end Wavefront.RayGeometry
