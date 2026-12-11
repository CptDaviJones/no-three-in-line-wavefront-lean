import Conjectures.NoThreeInLine.DensityGain.RayJumpSum
import Conjectures.NoThreeInLine.DensityGain.IntegerRay

/-! Equality of the normalized, signed strip integral bound with the
truncated integer computation of Prellberg, arXiv:2612.12629v1, Appendix A. -/

namespace Wavefront.JumpScale

open Finset IntegerRay RayGeometry

def jump (r s : Bool) (i J j : ℕ) : ℤ :=
  (cellHeight r s i j : ℤ) - ((if j = J then 0 else cellHeight r s i (j-1) : ℕ) : ℤ)

def cutAt (x y d N a startX : ℕ) (r s : Bool) (i j : ℕ) : ℕ :=
  crossing x y d N a j (max startX (i*Q)) (jump r s i (y/Q) j)

def clipWidth (i startX q : ℕ) : ℕ :=
  let R := (i+1)*Q
  R - min R (max (max startX (i*Q)) q)

def stripIntTerm (x y d N a startX : ℕ) (r s : Bool) (i j : ℕ) : ℤ :=
  jump r s i (y/Q) j * (clipWidth i startX (cutAt x y d N a startX r s i j) : ℤ)

private theorem row_value (r s : Bool) (i : Fin 6) (J j : ℕ) :
    rowHeight r s i J j = if J ≤ j then (cellHeight r s i.val j : ℝ) else 0 := by
  by_cases hj : j < 6
  · have hh := cellHeight_eq_pattern r s i ⟨j,hj⟩
    change cellHeight r s i.val j = _ at hh
    by_cases hJ : J ≤ j <;> cases r <;> cases s <;> simp [rowHeight, hj, hJ, hh, orient, Fin.revPerm]
  · simp [rowHeight, hj, cellHeight]

theorem row_delta_eq_zero (r s : Bool) (i : Fin 6) (J j : ℕ) (h : j < J) :
    rowHeight r s i J j - previous (rowHeight r s i J) j = 0 := by
  cases j with
  | zero => simp [previous, row_value, show ¬ J ≤ 0 by omega]
  | succ j => simp [previous, row_value, show ¬ J ≤ j+1 by omega, show ¬ J ≤ j by omega]

theorem row_delta_eq (r s : Bool) (i : Fin 6) (J j : ℕ) (h : J ≤ j) :
    rowHeight r s i J j - previous (rowHeight r s i J) j = (jump r s i.val J j : ℝ) := by
  cases j with
  | zero => have hJ : J = 0 := by omega
            simp [hJ, row_value, previous, jump]
  | succ j =>
    by_cases hj : j+1 = J
    · simp [row_value, previous, jump, hj, show ¬J ≤ j by omega]
    · simp [row_value, previous, jump, h, hj, show J ≤ j by omega]

private theorem scaled_width (U q i : ℕ) :
    (M:ℝ) * Ray.remainingWidth (max ((U:ℝ)/M) ((i:ℝ)/6))
        (((i:ℝ)+1)/6) ((q:ℝ)/M) = (clipWidth i U q : ℝ) := by
  have hr : 0 < (M:ℝ) := by norm_num [M,Q]
  have hedge (k : ℕ) : (k:ℝ)/6 = ((k*Q:ℕ):ℝ)/M := by
    simp only [Nat.cast_mul]
    norm_num [M,Q]
    ring
  have hrEdge : ((i:ℝ)+1)/6 = (((i+1)*Q : ℕ):ℝ)/M := by
    simpa only [Nat.cast_add, Nat.cast_one] using hedge (i+1)
  rw [hrEdge, hedge i]
  unfold Ray.remainingWidth clipWidth
  simp only [max_div_div_right hr.le, min_div_div_right hr.le, ← sub_div,
    Nat.cast_sub (min_le_left _ _), Nat.cast_min, Nat.cast_max]
  field_simp

private theorem cast_rangeSum (f : ℕ → ℤ) (lo len : ℕ) :
    ((rangeSum f lo len : ℤ) : ℝ) = rangeSum (fun j => (f j : ℝ)) lo len := by
  induction len with
  | zero => simp [rangeSum]
  | succ k ih => simp [rangeSum,ih]

private theorem trim {A : Type*} [AddCommMonoid A] (f g : ℕ → A) (lo n : ℕ)
    (h0 : ∀ j < lo, f j = 0) (h1 : ∀ j, lo ≤ j → f j = g j) :
    (∑ j ∈ range n, f j) = rangeSum g lo (n-lo) := by
  induction n with
  | zero => simp [rangeSum]
  | succ n ih =>
    rw [sum_range_succ, ih]
    by_cases hn : n < lo
    · rw [h0 n hn, add_zero, show n+1-lo = n-lo by omega]
    · rw [show n+1-lo = (n-lo)+1 by omega, rangeSum,
        show lo + (n-lo) = n by omega, h1 n (by omega)]

private theorem scaled_strip (x y d N a U : ℕ) (r s : Bool) (i : Fin 6) :
    (M:ℝ) * (∑ j ∈ range 7,
      (rowHeight r s i (y/Q) j - previous (rowHeight r s i (y/Q)) j) *
      Ray.remainingWidth (max ((U:ℝ)/M) ((i:ℝ)/6)) (((i:ℝ)+1)/6)
        ((cutAt x y d N a U r s i.val j : ℝ)/M)) =
      (strip x y d N a U r s i.val : ℝ) := by
  change _ = ((rangeSum (stripIntTerm x y d N a U r s i.val) (y/Q) (7-y/Q) : ℤ) : ℝ)
  rw [Finset.mul_sum, cast_rangeSum]
  apply trim
  · intro j hj
    rw [row_delta_eq_zero _ _ _ _ _ hj, zero_mul, mul_zero]
  · intro j hj
    rw [row_delta_eq _ _ _ _ _ hj, mul_left_comm, scaled_width]
    simp [stripIntTerm]

private theorem strip_zero (x y d N a U : ℕ) (r s : Bool) (i : ℕ) (hi : i < U/Q) :
    strip x y d N a U r s i = 0 := by
  have hR : (i+1)*Q ≤ U := (Nat.le_div_iff_mul_le (by decide : 0 < Q)).mp hi
  change rangeSum (stripIntTerm x y d N a U r s i) (y/Q) (7-y/Q) = 0
  rw [rangeSum_eq]
  apply sum_eq_zero
  intro j _
  have hz (q : ℕ) : clipWidth i U q = 0 := by
    dsimp only [clipWidth]
    rw [min_eq_left (hR.trans ((le_max_left U _).trans (le_max_left _ q))), Nat.sub_self]
  simp only [stripIntTerm, hz, Nat.cast_zero, mul_zero]

def integerStart (B : IntegerRay.Box) (N a : ℕ) (r s : Bool) : ℕ :=
  start (reflect r B.x B.width) (reflect s B.y B.width) B.width N a r s

noncomputable def integerCut (B : IntegerRay.Box) (N a : ℕ) (r s : Bool)
    (i : Fin 6) (j : ℕ) : ℝ :=
  (cutAt (reflect r B.x B.width) (reflect s B.y B.width) B.width N a
    (integerStart B N a r s) r s i.val j : ℝ)/M

/-- No geometric hypotheses are needed for this identity: it matches the
signed real sum, the omitted zero prefixes, and the integer scale exactly. -/
theorem jumpUpper_eq_ray (B : IntegerRay.Box) (N a : ℕ) (r s : Bool) :
    (M:ℝ) * jumpUpper r s ((integerStart B N a r s : ℝ)/M)
      ((reflect s B.y B.width)/Q) (integerCut B N a r s) = (ray B N a r s : ℝ) := by
  let x := reflect r B.x B.width
  let y := reflect s B.y B.width
  let U := integerStart B N a r s
  let f (i : ℕ) := strip x y B.width N a U r s i
  have hs : (M:ℝ) * jumpUpper r s ((U:ℝ)/M) (y/Q) (integerCut B N a r s) =
      ∑ i : Fin 6, (f i.val : ℝ) := by
    rw [jumpUpper, Finset.mul_sum]
    apply sum_congr rfl
    intro i _
    exact scaled_strip x y B.width N a U r s i
  rw [hs, Fin.sum_univ_eq_sum_range (fun i => (f i : ℝ)) 6]
  change _ = ((rangeSum f (U/Q) (6-U/Q) : ℤ) : ℝ)
  rw [cast_rangeSum]
  exact trim _ _ (U/Q) 6 (fun j hj => by simp [f, strip_zero _ _ _ _ _ _ _ _ _ hj])
    (fun _ _ => rfl)

end Wavefront.JumpScale
