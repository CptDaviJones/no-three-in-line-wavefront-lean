import Conjectures.NoThreeInLine.DensityGain.CornerScore

/-! Independent contiguous angular blocks permit bounded-memory rechecking
of a large integer upper sum. -/
namespace Wavefront.CornerScore

deriving instance DecidableEq for Four

theorem Four.eq_of_get {α : Type*} {x y : Four α} (h : ∀ i, x.get i = y.get i) : x = y := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  cases x
  cases y
  congr

def block (B : IntegerRay.Box) (N lo len : ℕ) : Four ℕ :=
  let part := fun axis neg => fourSum (fun a => squareVec B N a axis neg) lo len
  ((part 0 true).add (part 0 false)).add ((part 1 true).add (part 1 false))

theorem block_add (B : IntegerRay.Box) (N lo n m : ℕ) :
    block B N lo (n+m) = (block B N lo n).add (block B N (lo+n) m) := by
  apply Four.eq_of_get
  intro v
  simp only [block,Four.add,Four.get_zip,fourSum_get,Finset.sum_range_add,Nat.add_assoc]
  omega

theorem join_blocks {B : IntegerRay.Box} {N lo n m : ℕ} {u w : Four ℕ}
    (h₁ : block B N lo n = u) (h₂ : block B N (lo+n) m = w) :
    block B N lo (n+m) = u.add w := by rw [block_add,h₁,h₂]

theorem score_of_block {B : IntegerRay.Box} {N : ℕ} {w : Four ℕ}
    (h : block B N 0 N = w) : score B N = w.maxEntry := by
  change (block B N 0 N).maxEntry = w.maxEntry
  rw [h]

end Wavefront.CornerScore
