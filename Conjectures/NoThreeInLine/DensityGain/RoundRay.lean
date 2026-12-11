import Conjectures.NoThreeInLine.DensityGain.IntegerRay
import Conjectures.NoThreeInLine.DensityGain.WavefrontProgress

/-! Comparison of the integer floor and ceiling operations in the Appendix A
ray verifier with the actual geometric crossings. All lengths in this module
are expressed in units of one integer coordinate of the dilated board. -/
namespace Wavefront.Rounding
open Wavefront.IntegerRay

private theorem toNat_real (w : ℤ) : (w.toNat : ℝ) = max 0 (w:ℝ) := by
  by_cases h : 0 ≤ w
  · have h' : (0:ℝ) ≤ w := by exact_mod_cast h
    rw [max_eq_right h']
    exact_mod_cast Int.toNat_of_nonneg h
  · have h' : (w:ℝ) ≤ 0 := by exact_mod_cast le_of_not_ge h
    rw [max_eq_left h', Int.toNat_of_nonpos (le_of_not_ge h)]
    simp

theorem start_le_exit
    {X Y d N a : ℕ} (r s : Bool) {x y m : ℝ} (hN : 0 < N)
    (hyM : Y+d ≤ M)
    (hx : (X:ℝ) ≤ x) (hxd : x ≤ X+(d:ℝ)) (hyd : y ≤ Y+(d:ℝ))
    (hmlo : a/(N:ℝ) ≤ m) (hmhi : m ≤ ((a:ℝ)+1)/N) :
    (start X Y d N a r s : ℝ) ≤ x + Ray.entry x y (corner r) (corner s) m := by
  let w : ℤ := N*((corner r:ℤ)-X-d) + ((if s then a+1 else a : ℕ):ℤ)*((corner s:ℤ)-Y-d)
  let A : ℝ := ((corner r:ℝ)-x) + m*((corner s:ℝ)-y)
  have hNr : (0:ℝ) < N := by exact_mod_cast hN
  have hm : 0 ≤ m := (by positivity : 0 ≤ (a:ℝ)/N).trans hmlo
  have hlow := (div_le_iff₀ hNr).mp hmlo
  have hhigh := (le_div_iff₀ hNr).mp hmhi
  have hY : (Y:ℝ)+d ≤ M := by exact_mod_cast hyM
  have hside : ((if s then a+1 else a : ℕ):ℝ)*((corner s:ℝ)-Y-d) ≤
      m*N*((corner s:ℝ)-Y-d) := by
    cases s with
    | false =>
      simp only [Bool.false_eq_true,ite_false,corner]
      exact mul_le_mul_of_nonneg_right hlow (by linarith)
    | true =>
      simp only [ite_true,corner,Nat.cast_add,Nat.cast_one,Nat.cast_zero]
      exact mul_le_mul_of_nonpos_right hhigh (by linarith [Nat.cast_nonneg Y (α := ℝ), Nat.cast_nonneg d (α := ℝ)])
  have hw : (w:ℝ) ≤ (N:ℝ)*A := by
    dsimp [w,A]
    push_cast
    have h₁ := mul_le_mul_of_nonneg_left hxd hNr.le
    have h₂ := mul_le_mul_of_nonneg_left hyd (mul_nonneg hm hNr.le)
    push_cast at hside
    linarith
  have hmax : (w.toNat:ℝ) ≤ (N:ℝ)*max 0 A := by
    rw [toNat_real]
    exact max_le (by positivity) (hw.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) hNr.le))
  have hden : (N:ℝ)^2*(1+m^2) ≤ (N:ℝ)^2+((a:ℝ)+1)^2 := by
    nlinarith [pow_le_pow_left₀ (mul_nonneg hm hNr.le) hhigh 2]
  have hfloor :
      ((2*N*w.toNat/(N*N+(a+1)^2) : ℕ):ℝ) ≤
      2*(N:ℝ)*w.toNat/((N:ℝ)^2+((a:ℝ)+1)^2) := by
    convert (Nat.cast_div_le (α := ℝ) (m := 2*N*w.toNat) (n := N*N+(a+1)^2)) using 1
    push_cast
    ring
  change ((X+(2*N*w.toNat)/(N*N+(a+1)^2):ℕ):ℝ) ≤ _
  rw [Nat.cast_add]
  apply add_le_add hx
  apply hfloor.trans
  calc
    _ ≤ 2*(N:ℝ)*((N:ℝ)*max 0 A)/((N:ℝ)^2*(1+m^2)) :=
      div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hmax (by positivity)) (by positivity) hden
    _ = _ := by
      change _ = 2*max 0 A/(1+m^2)
      field_simp

private theorem ceiling_nat {n a : ℕ} (ha : 0 < a) :
    (n:ℝ)/a ≤ (((n+a-1)/a : ℕ):ℝ) := by
  apply (div_le_iff₀ (by exact_mod_cast ha : (0:ℝ) < a)).2
  have hr := Nat.mod_lt (n+a-1) ha
  have hq := Nat.mod_add_div (n+a-1) a
  have h : n ≤ a * ((n+a-1)/a) := by omega
  rw [mul_comm]
  exact_mod_cast h

theorem crossing_le {X Y d N a j L : ℕ} {jump : ℤ} {x y m : ℝ}
    (hj : j ≠ Y/Q) (hjump : 0 < jump) (he : Y+d ≤ j*Q) (_hN : 0 < N)
    (hx : (X:ℝ) ≤ x) (hy : y ≤ Y+(d:ℝ)) (hm : 0 < m)
    (hhi : m ≤ ((a:ℝ)+1)/N) :
    (crossing X Y d N a j L jump : ℝ) ≤ x + ((j*Q:ℕ)-y)/m := by
  simp only [crossing,ite_eq_right hj,ite_eq_left hjump,Nat.cast_add]
  have hh : (Y+d:ℕ) ≤ j*Q := he
  trans (X:ℝ) + (((j*Q:ℕ):ℝ)-((Y:ℝ)+d))/(((a:ℝ)+1)/N)
  · apply add_le_add le_rfl
    apply (Nat.cast_div_le (α := ℝ)).trans_eq
    rw [Nat.cast_mul, Nat.cast_sub hh, Nat.cast_add, Nat.cast_add, Nat.cast_one, div_div_eq_mul_div]
    ring
  · apply Ray.crossing_lower (X:ℝ) (Y:ℝ) (d:ℝ) x y (j*Q:ℕ) m _ hx hy _ hm hhi
    exact_mod_cast he

theorem crossing_ge {X Y d N a j L : ℕ} {jump : ℤ} {x y m : ℝ}
    (hj : j ≠ Y/Q) (hjump : jump ≤ 0) (he : Y ≤ j*Q) (ha : 0 < a) (hN : 0 < N)
    (hx : x ≤ X+(d:ℝ)) (hy : (Y:ℝ) ≤ y) (hy' : y ≤ (j*Q:ℕ))
    (hlo : (a:ℝ)/N ≤ m) :
    x + ((j*Q:ℕ)-y)/m ≤ (crossing X Y d N a j L jump : ℝ) := by
  simp only [crossing,ite_eq_right hj,ite_eq_right (not_lt.mpr hjump),ite_eq_right ha.ne',Nat.cast_add]
  trans (X:ℝ)+d + (((j*Q:ℕ):ℝ)-(Y:ℝ))/((a:ℝ)/N)
  · exact Ray.crossing_upper _ _ _ _ _ _ _ _ hx hy hy' (by positivity) hlo
  · apply add_le_add le_rfl
    apply le_trans _ (ceiling_nat (n := N*(j*Q-Y)) ha)
    simp only [div_div_eq_mul_div, Nat.cast_mul, Nat.cast_sub he]
    ring_nf
    exact le_rfl

/-- In the first slope bin an infinite upper crossing is represented by the
board edge. After clipping to a strip ending before that edge it is sufficient. -/
theorem crossing_zero_bin_clipped {X Y d N j L R : ℕ} {jump : ℤ} (q : ℝ)
    (hj : j ≠ Y/Q) (hjump : jump ≤ 0) (hR : R ≤ M) :
    min (R:ℝ) (max (L:ℝ) q) ≤ (crossing X Y d N 0 j L jump : ℝ) := by
  simp only [crossing,ite_eq_right hj,ite_eq_right (not_lt.mpr hjump),ite_true]
  exact (min_le_left _ _).trans (by exact_mod_cast hR)

end Wavefront.Rounding
