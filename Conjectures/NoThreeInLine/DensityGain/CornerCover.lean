import Conjectures.NoThreeInLine.DensityGain.CornerProof
import Conjectures.NoThreeInLine.DensityGain.CornerRegions
import Conjectures.NoThreeInLine.DensityGain.AngularDomain

/-! From a checked spatial root, or a family of roots at independently
chosen depths, to the actual angular integral throughout the board. -/
namespace Wavefront.CornerCover
open BoxCover ProfileCap IntegerRay

def rootBound (i j : Fin 6) : Prop :=
  ∀ x y, x ≤ y → contains (root i j) x y → energy x y ≤ 33/10

theorem from_corner {i j : Fin 6} (hij : i ≤ j) {d : ℕ}
    (hc : check CornerRegions.leaf d (root i j) = true) : rootBound i j := by
  intro x y hxy h
  apply check_sound (leaf := CornerRegions.leaf) (P := fun x y => energy x y ≤ 33/10)
    _ d _ hc hxy ⟨i.isLt,j.isLt⟩ hij h
  intro b hb _ hh x y _ hh'
  obtain ⟨hl,n,hn,hs⟩ := of_decide_eq_true hh
  have hv := CornerProof.energy_of_corner_score (peak := RegionalWideScores.peak) (BoardBoxes.aligned_integerBox b hb hl)
    (BoxCover.integer_box_contains (le_trans hl (by decide)) hh') hn (by simpa only [Nat.mul_comm] using hs)
  norm_num [RegionalWideScores.peak,M,Q] at hv
  linarith

theorem from_integer {i j : Fin 6} (hij : i ≤ j) {d : ℕ}
    (hc : check RegionalWideScores.leaf d (root i j) = true) : rootBound i j := by
  intro x y hxy h
  apply check_sound (leaf := RegionalWideScores.leaf) (P := fun x y => energy x y ≤ 33/10)
    _ d _ hc hxy ⟨i.isLt,j.isLt⟩ hij h
  intro b hb _ hh x y _ hh'
  obtain ⟨hl,n,hn,hs⟩ := of_decide_eq_true hh
  have hv := AngularDomain.energy_of_leaf hb hl hh' hn hs
  norm_num [RegionalWideScores.peak,M,Q] at hv
  linarith

theorem whole_square (h : ∀ i j : Fin 6, i ≤ j → rootBound i j) {x y : ℝ}
    (hx : x ∈ Set.Icc 0 1) (hy : y ∈ Set.Icc 0 1) : energy x y ≤ 33/10 := by
  have upper {u v : ℝ} (hu : u ∈ Set.Icc 0 1) (hv : v ∈ Set.Icc 0 1) (huv : u ≤ v) :
      energy u v ≤ 33/10 :=
    h (bin 6 (by norm_num) u) (bin 6 (by norm_num) v) (bin_mono 6 (by norm_num) huv)
      u v huv ⟨bin_contains 6 (by norm_num) hu,bin_contains 6 (by norm_num) hv⟩
  rcases le_total x y with hxy | hyx
  · exact upper hx hy hxy
  · rw [energy_swap]
    exact upper hy hx hyx

end Wavefront.CornerCover
