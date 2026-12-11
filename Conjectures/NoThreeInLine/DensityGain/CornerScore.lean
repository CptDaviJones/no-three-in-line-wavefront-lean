import Conjectures.NoThreeInLine.DensityGain.FastIntegerRay

/-! Four-corner integer scores for spatial interpolation of a ray. The original
corner order is lower left, lower right, upper left, upper right. Axis exchange
and reflections act on site coordinates while preserving those four labels. -/

namespace Wavefront.CornerScore

open IntegerRay

structure Four (α : Type*) where
  ll : α
  lr : α
  ul : α
  ur : α

namespace Four

def get {α : Type*} (p : Four α) (z : Fin 4) : α := ![p.ll,p.lr,p.ul,p.ur] z
def fill {α : Type*} (a : α) : Four α := ⟨a,a,a,a⟩
def map {α β : Type*} (f : α → β) (p : Four α) : Four β :=
  ⟨f p.ll, f p.lr, f p.ul, f p.ur⟩
def zip {α β γ : Type*} (f : α → β → γ) (p : Four α) (q : Four β) : Four γ :=
  ⟨f p.ll q.ll, f p.lr q.lr, f p.ul q.ul, f p.ur q.ur⟩
def sum {α : Type*} [Add α] (p : Four α) : α := (p.ll + p.lr) + (p.ul + p.ur)
def add {α : Type*} [Add α] (p q : Four α) : Four α := zip (· + ·) p q
def maxEntry (p : Four ℕ) : ℕ := max (max p.ll p.lr) (max p.ul p.ur)

theorem get_map {α β : Type*} (f : α → β) (p : Four α) (z : Fin 4) :
    (map f p).get z = f (p.get z) := by fin_cases z <;> rfl

theorem get_zip {α β γ : Type*} (f : α → β → γ) (p : Four α) (q : Four β) (z : Fin 4) :
    (zip f p q).get z = f (p.get z) (q.get z) := by fin_cases z <;> rfl

theorem get_fill {α : Type*} (a : α) (z : Fin 4) : (fill a).get z = a := by
  fin_cases z <;> rfl

theorem get_le_max (p : Four ℕ) (z : Fin 4) : p.get z ≤ p.maxEntry := by
  fin_cases z <;> simp [get, maxEntry]

end Four

def ceilDiv (a b : ℤ) : ℤ := -((-a) / b)

def vertexOffset (axis : Fin 2) (d : ℤ) : Four ℤ :=
  if axis.val = 0 then ⟨0,d,0,d⟩ else ⟨0,0,d,d⟩

def coordinates (b : IntegerRay.Box) (axis : Fin 2) (r s : Bool) : Four ℤ × Four ℤ :=
  let t := transpose b axis
  let xs := (vertexOffset axis b.width).map (fun d => if r then (M : ℤ) - t.x - d else t.x + d)
  let ys := (if axis.val = 0 then Four.mk (0 : ℤ) 0 b.width b.width else
    Four.mk 0 b.width 0 b.width).map (fun d => if s then (M : ℤ) - t.y - d else t.y + d)
  (xs,ys)

structure Setup where
  xs : Four ℤ
  ys : Four ℤ
  down : Four ℤ
  up : Four ℤ
  firstRow : ℕ

def setup (b : IntegerRay.Box) (N a : ℕ) (axis : Fin 2) (r s : Bool) : Setup :=
  let (xs,ys) := coordinates b axis r s
  let num := Four.zip (fun x y => 2 * (N : ℤ) *
    (N * ((corner r : ℤ) - x) + ((if s then a + 1 else a : ℕ) : ℤ) * ((corner s : ℤ) - y))) xs ys
  let denom : ℤ := N * (N : ℤ) + (a + 1 : ℤ) ^ 2
  ⟨xs,ys,Four.zip (fun x v => x + v / denom) xs num,
    Four.zip (fun x v => x + ceilDiv v denom) xs num,
    (reflect s (transpose b axis).y b.width) / Q⟩

/-- Candidate affine upper envelopes after taking their positive parts.
Strict comparison keeps the earliest candidate on ties. -/
def betterUpper (current next : Four ℤ) : Four ℤ :=
  let trial := next.map (max 0)
  if trial.sum < current.sum then trial else current

def takeLower (candidate : Four ℤ) : Four ℤ :=
  if 0 < candidate.sum then candidate else Four.fill 0

def crossingVec (p : Setup) (N a j : ℕ) (positive : Bool) : Four ℤ :=
  let numerator := p.ys.map (fun y => (N : ℤ) * (j * (Q : ℤ) - y))
  if positive then Four.zip (fun x v => x + v / ((a : ℤ) + 1)) p.xs numerator
  else if a = 0 then Four.fill M
  else Four.zip (fun x v => x + ceilDiv v a) p.xs numerator

def remaining (R : ℤ) (positions : Four ℤ) : Four ℤ := positions.map (R - ·)

def jumpVec (p : Setup) (N a i j : ℕ) (r s : Bool) : Four ℤ :=
  let old := if j = p.firstRow then 0 else cellHeight r s i (j - 1)
  let c : ℤ := (cellHeight r s i j : ℤ) - old
  if c = 0 then Four.fill 0 else
    let R : ℤ := (i + 1) * Q
    let base : Four ℤ := Four.fill Q
    let rx := remaining R p.xs
    let upper := 0 < c
    let rs := remaining R (if upper then p.down else p.up)
    let tail := if upper then
        let best := betterUpper (betterUpper base rx) rs
        if j = p.firstRow then best else betterUpper best (remaining R (crossingVec p N a j true))
      else
        let lo := Four.zip min (Four.zip min base rx) rs
        if j = p.firstRow then takeLower lo else
          takeLower (Four.zip min lo (remaining R (crossingVec p N a j false)))
    tail.map (c * ·)

def fourSum {α : Type*} [AddZeroClass α] (f : ℕ → Four α) (lo : ℕ) : ℕ → Four α
  | 0 => Four.fill 0
  | k + 1 => (fourSum f lo k).add (f (lo + k))

theorem fourSum_get {α : Type*} [AddCommMonoid α] (f : ℕ → Four α) (lo n : ℕ) (z : Fin 4) :
    (fourSum f lo n).get z = ∑ i ∈ Finset.range n, (f (lo+i)).get z := by
  induction n with
  | zero => simp [fourSum, Four.get_fill]
  | succ k ih => rw [fourSum, Four.add, Four.get_zip, ih, Finset.sum_range_succ]

def rayVec (B : IntegerRay.Box) (N a : ℕ) (axis : Fin 2) (r s : Bool) : Four ℤ :=
  let p := setup B N a axis r s
  fourSum (fun i => fourSum (fun j => jumpVec p N a i j r s) p.firstRow (7 - p.firstRow)) 0 6

def squareVec (B : IntegerRay.Box) (N a : ℕ) (axis : Fin 2) (neg : Bool) : Four ℕ :=
  let z := (rayVec B N a axis false neg).add (rayVec B N a axis true (!neg))
  let sq := z.map (fun x => x.natAbs ^ 2)
  let cap := (31 * M) ^ 2
  if 4 * cap < sq.sum then Four.fill cap else sq

def totals (B : IntegerRay.Box) (N : ℕ) : Four ℕ :=
  let part := fun axis neg => fourSum (fun a => squareVec B N a axis neg) 0 N
  ((part 0 true).add (part 0 false)).add ((part 1 true).add (part 1 false))

def score (B : IntegerRay.Box) (N : ℕ) : ℕ := (totals B N).maxEntry

theorem vertex_total_le_score (B : IntegerRay.Box) (N : ℕ) (z : Fin 4) :
    (∑ axis, ∑ neg, ∑ a ∈ Finset.range N, (squareVec B N a axis neg).get z) ≤ score B N := by
  have h := (totals B N).get_le_max z
  change _ ≤ (totals B N).maxEntry
  convert! h using 1
  simp [totals, Four.add, Four.get_zip, fourSum_get, Fin.sum_univ_two]

end Wavefront.CornerScore
