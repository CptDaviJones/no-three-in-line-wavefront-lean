import Conjectures.NoThreeInLine.DensityGain.CornerRegions

/-! Accepting a finite spatial subdivision remains valid after raising the
maximum subdivision depth. This aligns the individual root certificates. -/
namespace Wavefront.BoxCover

theorem check_grow {leaf : Box → Bool} {n m : ℕ} {b : Box} (hnm : n ≤ m)
    (h : check leaf n b = true) : check leaf m b = true := by
  induction n generalizing m b with
  | zero =>
    by_cases hpr : b.iy < b.ix
    · exact check_of_pruning hpr m
    · exact check_of_leaf (by simpa only [check,ite_eq_right hpr] using h) m
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      by_cases hpr : b.iy < b.ix
      · exact check_of_pruning hpr _
      by_cases hl : leaf b = true
      · exact check_of_leaf hl _
      have hnext : ∀ a c : Fin 2, check leaf n (child b a c) = true := by
        simpa [check,hpr,hl] using h
      exact check_of_children (fun a c => ih (by omega) (hnext a c))

end Wavefront.BoxCover

namespace Wavefront.CornerRegions
open BoxCover

set_option maxRecDepth 10000 in
theorem assemble_roots (leaf : Box → Bool)
    (h00 : check leaf 0 (root 0 0) = true)
    (h01 : check leaf 1 (root 0 1) = true)
    (h02 : check leaf 2 (root 0 2) = true)
    (h03 : check leaf 4 (root 0 3) = true)
    (h04 : check leaf 4 (root 0 4) = true)
    (h05 : check leaf 2 (root 0 5) = true)
    (h11 : check leaf 4 (root 1 1) = true)
    (h12 : check leaf 4 (root 1 2) = true)
    (h13 : check leaf 4 (root 1 3) = true)
    (h14 : check leaf 4 (root 1 4) = true)
    (h15 : check leaf 4 (root 1 5) = true)
    (h22 : check leaf 4 (root 2 2) = true)
    (h23 : check leaf 3 (root 2 3) = true)
    (h24 : check leaf 4 (root 2 4) = true)
    (h25 : check leaf 4 (root 2 5) = true)
    (h33 : check leaf 3 (root 3 3) = true)
    (h34 : check leaf 3 (root 3 4) = true)
    (h35 : check leaf 4 (root 3 5) = true)
    (h44 : check leaf 2 (root 4 4) = true)
    (h45 : check leaf 4 (root 4 5) = true)
    (h55 : check leaf 5 (root 5 5) = true)
    : checkRoots leaf 5 = true := by
  apply decide_eq_true
  intro i j
  fin_cases i <;> fin_cases j
  · exact @check_grow leaf 0 5 (root 0 0) (by decide) h00
  · exact @check_grow leaf 1 5 (root 0 1) (by decide) h01
  · exact @check_grow leaf 2 5 (root 0 2) (by decide) h02
  · exact @check_grow leaf 4 5 (root 0 3) (by decide) h03
  · exact @check_grow leaf 4 5 (root 0 4) (by decide) h04
  · exact @check_grow leaf 2 5 (root 0 5) (by decide) h05
  · exact @check_of_pruning leaf (root 1 0) (by decide) 5
  · exact @check_grow leaf 4 5 (root 1 1) (by decide) h11
  · exact @check_grow leaf 4 5 (root 1 2) (by decide) h12
  · exact @check_grow leaf 4 5 (root 1 3) (by decide) h13
  · exact @check_grow leaf 4 5 (root 1 4) (by decide) h14
  · exact @check_grow leaf 4 5 (root 1 5) (by decide) h15
  · exact @check_of_pruning leaf (root 2 0) (by decide) 5
  · exact @check_of_pruning leaf (root 2 1) (by decide) 5
  · exact @check_grow leaf 4 5 (root 2 2) (by decide) h22
  · exact @check_grow leaf 3 5 (root 2 3) (by decide) h23
  · exact @check_grow leaf 4 5 (root 2 4) (by decide) h24
  · exact @check_grow leaf 4 5 (root 2 5) (by decide) h25
  · exact @check_of_pruning leaf (root 3 0) (by decide) 5
  · exact @check_of_pruning leaf (root 3 1) (by decide) 5
  · exact @check_of_pruning leaf (root 3 2) (by decide) 5
  · exact @check_grow leaf 3 5 (root 3 3) (by decide) h33
  · exact @check_grow leaf 3 5 (root 3 4) (by decide) h34
  · exact @check_grow leaf 4 5 (root 3 5) (by decide) h35
  · exact @check_of_pruning leaf (root 4 0) (by decide) 5
  · exact @check_of_pruning leaf (root 4 1) (by decide) 5
  · exact @check_of_pruning leaf (root 4 2) (by decide) 5
  · exact @check_of_pruning leaf (root 4 3) (by decide) 5
  · exact @check_grow leaf 2 5 (root 4 4) (by decide) h44
  · exact @check_grow leaf 4 5 (root 4 5) (by decide) h45
  · exact @check_of_pruning leaf (root 5 0) (by decide) 5
  · exact @check_of_pruning leaf (root 5 1) (by decide) 5
  · exact @check_of_pruning leaf (root 5 2) (by decide) 5
  · exact @check_of_pruning leaf (root 5 3) (by decide) 5
  · exact @check_of_pruning leaf (root 5 4) (by decide) 5
  · exact @check_grow leaf 5 5 (root 5 5) (by decide) h55

end Wavefront.CornerRegions
