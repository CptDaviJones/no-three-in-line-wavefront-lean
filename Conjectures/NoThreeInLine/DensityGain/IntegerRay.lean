import Conjectures.NoThreeInLine.DensityGain.WavefrontProgress

/-! Integer upper sums from the appendix of Thomas Prellberg,
A discrete wavefront construction for the no-three-in-line problem,
arXiv 2612.12629v1. Heights are ten times the density; coordinates are
dilated by 196608. Signed differences of adjacent heights are integral. -/

namespace Wavefront.IntegerRay

def Q : ℕ := 32768
def M : ℕ := 6 * Q

structure Box where
  x : ℕ
  y : ℕ
  width : ℕ

def reflect (reversed : Bool) (x d : ℕ) : ℕ :=
  if reversed then M - (x + d) else x

def corner (reversed : Bool) : ℕ := if reversed then 0 else M

private def rowWord : ℕ → ℕ
  | 0 => 661386080
  | 1 => 717634555
  | 2 => 514069980
  | 3 => 411279767
  | 4 => 343157142
  | 5 => 312884915
  | _ => 0

def cellHeight (r s : Bool) (i j : ℕ) : ℕ :=
  if i < 6 ∧ j < 6 then
    let a := if r then 5 - i else i
    let b := if s then 5 - j else j
    (rowWord a >>> (5 * b)) % 32
  else 0

theorem cellHeight_eq_pattern : ∀ (r s : Bool) (i j : Fin 6),
    cellHeight r s i.val j.val =
      NoThreeInLineWavefront.pattern (if r then Fin.rev i else i) (if s then Fin.rev j else j) := by
  decide +kernel

theorem top_jump_height (r s : Bool) (i : ℕ) : cellHeight r s i 6 = 0 := by simp [cellHeight]

def start (x y d N a : ℕ) (r s : Bool) : ℕ :=
  let w : ℤ := N * ((corner r : ℤ) - x - d) +
    ((if s then a + 1 else a : ℕ) : ℤ) * ((corner s : ℤ) - y - d)
  x + (2 * N * w.toNat) / (N * N + (a + 1) ^ 2)

def crossing (x y d N a j L : ℕ) (jump : ℤ) : ℕ :=
  if j = y / Q then L
  else if 0 < jump then x + (N * (j * Q - (y + d))) / (a + 1)
  else if a = 0 then M
  else x + d + (N * (j * Q - y) + a - 1) / a

/-- Sum a consecutive range without materializing its points. -/
def rangeSum {α : Type*} [AddMonoid α] (f : ℕ → α) (lo : ℕ) : ℕ → α
  | 0 => 0
  | k + 1 => rangeSum f lo k + f (lo + k)

theorem rangeSum_eq {α : Type*} [AddCommMonoid α] (f : ℕ → α) (lo len : ℕ) :
    rangeSum f lo len = ∑ i ∈ Finset.range len, f (lo + i) := by
  induction len with
  | zero => simp [rangeSum]
  | succ k ih => rw [rangeSum, ih, Finset.sum_range_succ]

/-- The reflected lower corner (x,y) is used throughout one strip. The
first jump has prior height zero, and row six returns to height zero. -/
def strip (x y d N a startX : ℕ) (r s : Bool) (i : ℕ) : ℤ :=
  let L := max startX (i * Q)
  let R := (i + 1) * Q
  let first := y / Q
  rangeSum (fun j =>
    let old := if j = first then 0 else cellHeight r s i (j - 1)
    let jump : ℤ := (cellHeight r s i j : ℤ) - old
    let q := crossing x y d N a j L jump
    jump * ((R - min R (max L q) : ℕ) : ℤ)) first (7 - first)

def ray (B : Box) (N a : ℕ) (flipX flipY : Bool) : ℤ :=
  let x := reflect flipX B.x B.width
  let y := reflect flipY B.y B.width
  let u := start x y B.width N a flipX flipY
  let i := u / Q
  rangeSum (strip x y B.width N a u flipX flipY) i (6 - i)

def transpose (B : Box) (axis : Fin 2) : Box :=
  if axis.val = 0 then B else ⟨B.y, B.x, B.width⟩

def chord (B : Box) (N a : ℕ) (axis : Fin 2) (neg : Bool) : ℤ :=
  let T := transpose B axis
  min (31 * (M : ℤ)) (ray T N a false neg + ray T N a true (!neg))

/-- Squaring the absolute value gives exactly the square of the signed
integer used in the published verification program. -/
def binBound (B : Box) (N : ℕ) (axis : Fin 2) (neg : Bool) (a : ℕ) : ℕ :=
  (chord B N a axis neg).natAbs

def score (B : Box) (N : ℕ) : ℕ :=
  let part := fun axis neg => rangeSum (fun a => (binBound B N axis neg a) ^ 2) 0 N
  (part 0 true + part 0 false) + (part 1 true + part 1 false)

theorem score_eq (B : Box) (N : ℕ) :
    score B N = ∑ axis, ∑ neg, ∑ a ∈ Finset.range N, (binBound B N axis neg a) ^ 2 := by
  simp [score, rangeSum_eq, Fin.sum_univ_two]

theorem reflected_interval {x d : ℕ} (h : x + d ≤ M) :
    reflect true x d + d = M - x ∧ reflect true x d + (x + d) = M := by
  simp only [reflect, ite_true]
  omega

end Wavefront.IntegerRay
