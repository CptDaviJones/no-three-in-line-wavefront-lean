import Conjectures.NoThreeInLine.DensityGain.CornerChoices
import Conjectures.NoThreeInLine.DensityGain.CornerBlocks

/-! Zero columns and zero tails of the four-corner certificate have no
effect on any spatial vertex. -/
namespace Wavefront.CornerScore

open IntegerRay

private abbrev zeroVec : Four ℤ := Four.fill 0
private def nonneg4 (p : Four ℤ) : Prop := 0 ≤ p.ll ∧ 0 ≤ p.lr ∧ 0 ≤ p.ul ∧ 0 ≤ p.ur
private def nonpos4 (p : Four ℤ) : Prop := p.ll ≤ 0 ∧ p.lr ≤ 0 ∧ p.ul ≤ 0 ∧ p.ur ≤ 0

def minimum (p : Four ℤ) : ℤ := min (min p.ll p.lr) (min p.ul p.ur)

private theorem remaining_nonpos (R : ℤ) (p : Four ℤ) (h : R ≤ minimum p) :
    nonpos4 (remaining R p) := by
  simp [minimum,le_min_iff] at h
  simpa [nonpos4,remaining,Four.map,sub_nonpos] using h

private theorem sum_nonneg {p : Four ℤ} (h : nonneg4 p) : 0 ≤ p.sum := by
  unfold nonneg4 at h
  unfold Four.sum
  omega

private theorem zero_of_nonpos_sum {p : Four ℤ} (h : nonneg4 p) (e : p.sum ≤ 0) : p = zeroVec := by
  cases p with
  | mk a b c d =>
    change 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ d at h
    change (a+b)+(c+d) ≤ 0 at e
    change Four.mk a b c d = Four.mk 0 0 0 0
    congr <;> omega

private theorem clip_nonneg (q : Four ℤ) : nonneg4 (q.map (max 0)) := by
  simp [nonneg4,Four.map]

private theorem clip_zero {q : Four ℤ} (h : nonpos4 q) : q.map (max 0) = zeroVec := by
  simp only [nonpos4] at h
  simp [Four.map,Four.fill,h]

private theorem better_nonneg {p : Four ℤ} (hp : nonneg4 p) (q : Four ℤ) :
    nonneg4 (betterUpper p q) := by
  by_cases h : (q.map (max 0)).sum < p.sum <;> simp [betterUpper,h,clip_nonneg,hp]

private theorem better_zero_first (q : Four ℤ) : betterUpper zeroVec q = zeroVec := by
  have h := sum_nonneg (clip_nonneg q)
  simp only [betterUpper,show zeroVec.sum = 0 from rfl,ite_eq_right (not_lt.mpr h)]

private theorem better_zero_second {p q : Four ℤ} (hp : nonneg4 p) (hq : nonpos4 q) :
    betterUpper p q = zeroVec := by
  simp only [betterUpper,clip_zero hq,show zeroVec.sum = 0 from rfl]
  split
  · rfl
  · exact zero_of_nonpos_sum hp (by omega)

private theorem min_nonpos_left {p : Four ℤ} (q : Four ℤ) (h : nonpos4 p) :
    nonpos4 (Four.zip min p q) := by
  simp [Four.zip,nonpos4] at *
  grind

private theorem min_nonpos_right (p : Four ℤ) {q : Four ℤ} (h : nonpos4 q) :
    nonpos4 (Four.zip min p q) := by
  simp [Four.zip,nonpos4] at *
  grind

private theorem take_zero {p : Four ℤ} (h : nonpos4 p) : takeLower p = zeroVec := by
  have hs : ¬ 0 < p.sum := by
    unfold nonpos4 at h
    unfold Four.sum
    omega
  simp [takeLower,hs]

private theorem better_zero_pair (x s : Four ℤ) (h : nonpos4 x ∨ nonpos4 s) :
    betterUpper (betterUpper (Four.fill (Q:ℤ)) x) s = zeroVec := by
  have hb : nonneg4 (Four.fill (Q:ℤ)) := by simp [nonneg4, Four.fill]
  rcases h with hx | hs
  · rw [better_zero_second hb hx,better_zero_first]
  · exact better_zero_second (better_nonneg hb _) hs

private theorem lower_zero_pair (x s : Four ℤ) (h : nonpos4 x ∨ nonpos4 s) :
    nonpos4 (Four.zip min (Four.zip min (Four.fill (Q:ℤ)) x) s) := by
  rcases h with hx | hs
  · exact min_nonpos_left _ (min_nonpos_right _ hx)
  · exact min_nonpos_right _ hs

def columnThreshold (p : Setup) : ℤ :=
  max (minimum p.xs) (min (minimum p.down) (minimum p.up))

theorem jumpVec_zero_cross (p : Setup) (N a i j : ℕ) (r s : Bool)
    (hj : j ≠ p.firstRow)
    (hpq : ((i:ℤ)+1)*Q ≤ minimum (crossingVec p N a j true))
    (hnq : ((i:ℤ)+1)*Q ≤ minimum (crossingVec p N a j false)) :
    jumpVec p N a i j r s = Four.fill 0 := by
  let c := jumpHeight p i j r s
  have hc : ((cellHeight r s i j : ℤ) - ↑(if j=p.firstRow then 0 else cellHeight r s i (j-1) : ℕ)) = c := rfl
  have map0 : zeroVec.map (c*·) = zeroVec := by simp [Four.map,Four.fill]
  by_cases hz : c=0
  · simp only [jumpVec,hc,hz,ite_true]
  by_cases hp : 0<c
  · have hb : nonneg4 (Four.fill (Q:ℤ)) := by simp [nonneg4, Four.fill]
    simp only [jumpVec,hc,hz,hp,ite_false,ite_true]
    simp only [ite_eq_right hj]
    rw [better_zero_second (better_nonneg (better_nonneg hb _) _) (remaining_nonpos _ _ hpq),map0]
  · simp only [jumpVec,hc,hz,hp,ite_false]
    simp only [ite_eq_right hj]
    rw [take_zero (min_nonpos_right _ (remaining_nonpos _ _ hnq)),map0]

theorem jumpVec_zero_column (p : Setup) (N a i j : ℕ) (r s : Bool)
    (h : ((i:ℤ)+1)*Q ≤ columnThreshold p) : jumpVec p N a i j r s = zeroVec := by
  let R : ℤ := (i+1)*Q
  have hh (t : Bool) : nonpos4 (remaining R p.xs) ∨
      nonpos4 (remaining R (if t then p.down else p.up)) := by
    rcases (le_max_iff.mp h) with hx | hs
    · exact Or.inl (remaining_nonpos _ _ hx)
    · right
      cases t
      · exact remaining_nonpos _ _ (le_min_iff.mp hs).2
      · exact remaining_nonpos _ _ (le_min_iff.mp hs).1
  let c := jumpHeight p i j r s
  have hc : ((cellHeight r s i j : ℤ) - ↑(if j=p.firstRow then 0 else cellHeight r s i (j-1) : ℕ)) = c := rfl
  have map0 : zeroVec.map (c*·) = zeroVec := by simp [Four.map,Four.fill]
  by_cases hz : c=0
  · simp only [jumpVec,hc,hz,ite_true]
  by_cases hp : 0<c
  · have hpos := better_zero_pair _ _ (hh true)
    simp only [ite_true] at hpos
    simp only [jumpVec,hc,hz,hp,ite_false,ite_true]
    rw [hpos,better_zero_first,ite_self,map0]
  · have hneg := lower_zero_pair _ _ (hh false)
    simp only [Bool.false_eq_true,ite_false] at hneg
    simp only [jumpVec,hc,hz,hp,ite_false]
    rw [take_zero hneg,take_zero (min_nonpos_left _ hneg),ite_self,map0]

def fastRayVec (B : IntegerRay.Box) (N a : ℕ) (axis : Fin 2) (r s : Bool) : Four ℤ :=
  let p := setup B N a axis r s
  fourSum (fun i => if ((i:ℤ)+1)*Q ≤ columnThreshold p then zeroVec else
    fourSum (fun j => jumpVec p N a i j r s) p.firstRow (7-p.firstRow)) 0 6

theorem fastRayVec_eq (B : IntegerRay.Box) (N a : ℕ) (axis : Fin 2) (r s : Bool) :
    fastRayVec B N a axis r s = rayVec B N a axis r s := by
  let p := setup B N a axis r s
  apply congrArg (fun f => fourSum f 0 6)
  funext i
  split
  · rename_i h
    apply Four.eq_of_get
    intro v
    have hh (j : ℕ) := jumpVec_zero_column (setup B N a axis r s) N a i j r s h
    simp only [fourSum_get,hh,Four.get_fill,Finset.sum_const_zero]
  · rfl

def fastSquareVec (B : IntegerRay.Box) (N a : ℕ) (axis : Fin 2) (neg : Bool) : Four ℕ :=
  let z := (fastRayVec B N a axis false neg).add (fastRayVec B N a axis true (!neg))
  let sq := z.map (fun x => x.natAbs ^ 2)
  let cap := (31 * M) ^ 2
  if 4 * cap < sq.sum then Four.fill cap else sq

theorem fastSquareVec_eq (B : IntegerRay.Box) (N a : ℕ) (axis : Fin 2) (neg : Bool) :
    fastSquareVec B N a axis neg = squareVec B N a axis neg := by
  simp only [fastSquareVec,squareVec,fastRayVec_eq]

def fastBlock (B : IntegerRay.Box) (N lo len : ℕ) : Four ℕ :=
  let part := fun axis neg => fourSum (fun a => fastSquareVec B N a axis neg) lo len
  ((part 0 true).add (part 0 false)).add ((part 1 true).add (part 1 false))

theorem fastBlock_eq (B : IntegerRay.Box) (N lo len : ℕ) :
    fastBlock B N lo len = block B N lo len := by
  simp only [fastBlock,block,fastSquareVec_eq]

end Wavefront.CornerScore
