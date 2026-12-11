import Conjectures.NoThreeInLine.DensityGain.CornerScore
import Conjectures.NoThreeInLine.DensityGain.CornerInterpolation

/-! Each signed four-corner jump uses one common branch across the four
vertices. The redundant fourth branch in the first row equals the strip width. -/

namespace Wavefront.CornerScore

open IntegerRay

def jumpHeight (p : Setup) (i j : ℕ) (r s : Bool) : ℤ :=
  (cellHeight r s i j : ℤ) - (if j = p.firstRow then 0 else cellHeight r s i (j-1) : ℕ)

def branchVectors (p : Setup) (N a i j : ℕ) (upper : Bool) : Fin 4 → Four ℤ :=
  let R : ℤ := (i+1)*Q
  ![Four.fill Q, remaining R p.xs, remaining R (if upper then p.down else p.up),
    if j = p.firstRow then Four.fill Q else remaining R (crossingVec p N a j upper)]

def bounds (p : Setup) (N a i j : ℕ) (upper : Bool) (k v : Fin 4) : ℝ :=
  ((branchVectors p N a i j upper k).get v : ℝ)

private theorem better_cases (x y : Four ℤ) :
    betterUpper x y = x ∨ betterUpper x y = y.map (max 0) := by
  by_cases h : (y.map (max 0)).sum < x.sum <;> simp [betterUpper,h]

private theorem upper_choice (f : Prop) [Decidable f] (x s t : Four ℤ) :
    let b := Four.fill (Q : ℤ)
    let u := betterUpper (betterUpper b x) s
    ∃ k : Fin 4, (if f then u else betterUpper u t) =
      (![b,x,s,if f then b else t] k).map (max 0) := by
  let b := Four.fill (Q : ℤ)
  let u := betterUpper (betterUpper b x) s
  change ∃ k : Fin 4, (if f then u else betterUpper u t) = _
  have hu : u = b ∨ u = x.map (max 0) ∨ u = s.map (max 0) := by
    rcases better_cases (betterUpper b x) s with h | h
    · rcases better_cases b x with e | e
      · exact Or.inl (h.trans e)
      · exact Or.inr (Or.inl (h.trans e))
    · exact Or.inr (Or.inr h)
  have haveU : ∃ k : Fin 4, u = (![b,x,s,if f then b else t] k).map (max 0) := by
    rcases hu with e | e | e
    · exact ⟨0,e⟩
    · exact ⟨1,e⟩
    · exact ⟨2,e⟩
  by_cases hf : f
  · rw [ite_eq_left hf]
    exact haveU
  · rw [ite_eq_right hf]
    rcases better_cases u t with e | e
    · rw [e]
      exact haveU
    · refine ⟨3,?_⟩
      change betterUpper u t = (if f then b else t).map (max 0)
      simpa only [ite_eq_right hf] using e

private theorem lower_choice (f : Prop) [Decidable f] (x s t : Four ℤ) :
    let b := Four.fill (Q : ℤ)
    let l := Four.zip min (Four.zip min b x) s
    let m : Fin 4 → Four ℤ := ![b,x,s,if f then b else t]
    ∃ choose : Bool, ∀ v, ((if f then takeLower l else takeLower (Four.zip min l t)).get v) =
      if choose then min (min ((m 0).get v) ((m 1).get v)) (min ((m 2).get v) ((m 3).get v))
      else 0 := by
  let b := Four.fill (Q : ℤ)
  let l := Four.zip min (Four.zip min b x) s
  let c := if f then l else Four.zip min l t
  refine ⟨decide (0 < c.sum),?_⟩
  intro v
  change (if f then takeLower l else takeLower (Four.zip min l t)).get v =
    if decide (0 < c.sum) then min (min (b.get v) (x.get v))
      (min (s.get v) ((if f then b else t).get v)) else 0
  by_cases hf : f <;> by_cases hc : 0 < c.sum <;>
    simp only [c,hf,ite_true,ite_false] at hc <;>
    simp only [c,hf,ite_true,ite_false,takeLower,hc,decide_true,decide_false,Bool.false_eq_true,
      l,Four.get_zip,Four.get_fill] <;> grind

/-- Every vertex uses the same candidate and the same decision to take a
strictly positive total lower proxy. Both witnesses may vary between jumps. -/
theorem jumpVec_eq_vertexJump (p : Setup) (N a i j : ℕ) (r s : Bool) :
    ∃ pick : Fin 4, ∃ useLower : Bool, ∀ v,
      ((jumpVec p N a i j r s).get v : ℝ) =
        Corners.vertexJump (jumpHeight p i j r s : ℝ) pick useLower
          (bounds p N a i j true) (bounds p N a i j false) v := by
  let c := jumpHeight p i j r s
  let R : ℤ := (i+1)*Q
  let base : Four ℤ := Four.fill Q
  let x := remaining R p.xs
  have hdef : ((cellHeight r s i j : ℤ) - ↑(if j=p.firstRow then 0 else cellHeight r s i (j-1) : ℕ)) = c := rfl
  by_cases hz : c = 0
  · refine ⟨0,false,?_⟩
    intro v
    change (↑((jumpVec p N a i j r s).get v) : ℝ) = Corners.vertexJump (c:ℝ) _ _ _ _ _
    simp only [jumpVec,hdef,hz,ite_true,
      Four.get_fill,Corners.vertexJump,Int.cast_zero,zero_mul,lt_irrefl,ite_false]
  by_cases hp : 0 < c
  · let sa := remaining R p.down
    let t := remaining R (crossingVec p N a j true)
    obtain ⟨k,hk⟩ := upper_choice (j=p.firstRow) x sa t
    refine ⟨k,false,?_⟩
    intro v
    have hr : (0:ℝ)<c := by exact_mod_cast hp
    change (↑((jumpVec p N a i j r s).get v) : ℝ) = Corners.vertexJump (c:ℝ) _ _ _ _ _
    simp only [jumpVec,hdef,hz,hp,ite_false,ite_true,
      Four.get_map,Corners.vertexJump,hr]
    change (↑(c * (if j=p.firstRow then betterUpper (betterUpper base x) sa
      else betterUpper (betterUpper (betterUpper base x) sa) t).get v) : ℝ) = _
    rw [hk,Four.get_map]
    push_cast
    rfl
  · let sa := remaining R p.up
    let t := remaining R (crossingVec p N a j false)
    obtain ⟨b,hb⟩ := lower_choice (j=p.firstRow) x sa t
    refine ⟨0,b,?_⟩
    intro v
    have hr : ¬ (0:ℝ)<c := by exact_mod_cast hp
    change (↑((jumpVec p N a i j r s).get v) : ℝ) = Corners.vertexJump (c:ℝ) _ _ _ _ _
    simp only [jumpVec,hdef,hz,hp,ite_false,
      Four.get_map,Corners.vertexJump,hr]
    change (↑(c * (if j=p.firstRow then takeLower (Four.zip min (Four.zip min base x) sa)
      else takeLower (Four.zip min (Four.zip min (Four.zip min base x) sa) t)).get v) : ℝ) = _
    rw [hb]
    cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true,Corners.min4,Int.cast_mul,
      Int.cast_min,Int.cast_zero]; rfl

end Wavefront.CornerScore
