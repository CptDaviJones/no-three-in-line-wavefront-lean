import Conjectures.NoThreeInLine.DensityGain.IntegerRay

namespace Wavefront.FastIntegerRay

open IntegerRay

def natSum (f : ℕ → ℕ) (lo : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => Nat.add (natSum f lo k) (f (Nat.add lo k))

def lowJump (x y d N a j L : ℕ) (up : Bool) : ℕ :=
  if j = y / Q then L
  else if up then x + (N * (j * Q - (y + d))) / (a + 1)
  else if a = 0 then M
  else x + d + (N * (j * Q - y) + a - 1) / a

def unsignedStrip (x y d N a startX : ℕ) (r s : Bool) (i : ℕ) : ℕ :=
  let L := max startX (i * Q)
  let R := (i + 1) * Q
  let first := y / Q
  natSum (fun j =>
    let old := if j = first then 0 else cellHeight r s i (j - 1)
    let v := cellHeight r s i j
    let cut := lowJump x y d N a j L (decide (old < v))
    let width := R - min R (max L cut)
    (31 * Q + v * width) - old * width) first (7 - first)

def fastRay (B : Box) (N a : ℕ) (r s : Bool) : ℤ :=
  let x := reflect r B.x B.width
  let y := reflect s B.y B.width
  let u := start x y B.width N a r s
  let i := u / Q
  let offset := 31 * Q * (7 - y / Q) * (6 - i)
  let plus := natSum (unsignedStrip x y B.width N a u r s) i (6 - i)
  (plus : ℤ) - offset

def fastScore (B : Box) (N : ℕ) : ℕ :=
  let part := fun axis neg =>
    let T := transpose B axis
    natSum (fun a =>
      let z := min (31 * (M : ℤ)) (fastRay T N a false neg + fastRay T N a true (!neg))
      z.natAbs ^ 2) 0 N
  (part 0 true + part 0 false) + (part 1 true + part 1 false)

theorem natSum_eq (f : ℕ → ℕ) (lo len : ℕ) :
    natSum f lo len = rangeSum f lo len := by
  induction len with
  | zero => rfl
  | succ k ih => exact congrArg (· + f (lo + k)) ih

private theorem sum_shift (f : ℕ → ℤ) (g : ℕ → ℕ) (offset : ℤ)
    (he : ∀ i, (g i : ℤ) = f i + offset) (lo len : ℕ) :
    (natSum g lo len : ℤ) = rangeSum f lo len + offset * len := by
  induction len with
  | zero => simp [natSum, rangeSum]
  | succ k ih =>
    change (↑(natSum g lo k + g (lo + k)) : ℤ) =
      rangeSum f lo k + f (lo + k) + offset * ↑(k + 1)
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_one, ih, he]
    ring

private theorem shifted_term (v old width : ℕ) (ho : old ≤ 31) (hw : width ≤ Q) :
    ((31 * Q + v * width - old * width : ℕ) : ℤ) =
      ((v : ℤ) - old) * width + (31 * Q : ℕ) := by
  have h := (Nat.mul_le_mul ho hw).trans (Nat.le_add_right (31 * Q) (v * width))
  rw [Nat.cast_sub h]
  push_cast
  ring

private theorem height_le (r s : Bool) (i j : ℕ) : cellHeight r s i j ≤ 31 := by
  unfold cellHeight
  split
  · exact Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0 < 32))
  · decide

private theorem lowJump_eq (x y d N a j L v old : ℕ) :
    lowJump x y d N a j L (decide (old < v)) = crossing x y d N a j L ((v : ℤ) - old) := by
  simp [lowJump, crossing]

theorem unsignedStrip_eq (x y d N a startX : ℕ) (r s : Bool) (i : ℕ) :
    (unsignedStrip x y d N a startX r s i : ℤ) =
      strip x y d N a startX r s i + ((31 * Q : ℕ) : ℤ) * (7 - y / Q : ℕ) := by
  unfold unsignedStrip strip
  apply sum_shift
  intro j
  dsimp only
  rw [lowJump_eq]
  apply shifted_term
  · split
    · decide
    · apply height_le
  · have hl : i * Q ≤ max startX (i * Q) := le_max_right _ _
    have hr : (i + 1) * Q = i * Q + Q := Nat.succ_mul _ _
    omega

theorem fastRay_eq (B : Box) (N a : ℕ) (r s : Bool) :
    fastRay B N a r s = ray B N a r s := by
  unfold fastRay ray
  dsimp only
  rw [sum_shift _ _ _ (unsignedStrip_eq _ _ _ _ _ _ _ _)]
  push_cast
  ring

theorem fastScore_eq (B : Box) (N : ℕ) : fastScore B N = score B N := by
  simp only [fastScore, score, chord, binBound, natSum_eq, fastRay_eq]

end Wavefront.FastIntegerRay
