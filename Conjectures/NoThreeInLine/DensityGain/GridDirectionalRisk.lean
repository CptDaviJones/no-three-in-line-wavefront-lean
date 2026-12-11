import Conjectures.NoThreeInLine.DensityGain.GridLineSampling
import Conjectures.NoThreeInLine.DensityGain.UniformDirections

/-! Earlier sites grouped by primitive signed lattice directions.
Uniform error in the sum of their squared masses. -/
namespace Wavefront.GridDirectionalRisk
open JointScan GridProfile GridLineSampling Slices ProfileCap SweepApplication Finset

noncomputable def sites (k : ℕ) (p : Point) (d : ℕ) (b : ℤ) : Finset Point := by
  classical
  exact ((board (6*k)).erase p).filter fun z =>
    radiusKey (6*k) p ≤ radiusKey (6*k) z ∧ ∃ t : ℤ,
      (z.1:ℤ) = p.1 + (d:ℤ)*t ∧ (z.2:ℤ) = p.2 + b*t

noncomputable def mass (k : ℕ) (p : Point) (d : ℕ) (b : ℤ) :=
  ∑ z ∈ sites k p d b, weight k z

def directions (d : ℕ) : Finset ℤ :=
  ((Icc (-(d:ℤ)) d).filter fun b => b.natAbs.Coprime d).erase 0

noncomputable def leading (k : ℕ) (p : Point) (d : ℕ) (b : ℤ) :=
  let x := mid (6*k) p.1
  let y := mid (6*k) p.2
  scale * profile x y (radiusSq x y) ((b:ℝ)/d)

theorem mass_le {k d : ℕ} (hk : 0 < k) (hd : 0 < d) {p : Point}
    (hp : p ∈ board (6*k)) {b : ℤ} (hb : b ≠ 0) :
    mass k p d b ≤ leading k p d b/d + (541/5)*scale/(6*(k:ℝ)) := by
  classical
  let S := sites k p d b
  have h (z : Point) (hz : z ∈ S) :
      (z ≠ p ∧ z ∈ board (6*k)) ∧ radiusKey (6*k) p ≤ radiusKey (6*k) z ∧
      ∃ t : ℤ, (z.1:ℤ) = p.1 + (d:ℤ)*t ∧ (z.2:ℤ) = p.2 + b*t := by
    simpa [S,sites] using hz
  let t (z : Point) := if hz : z ∈ S then ((h z hz).2.2).choose else 0
  have ht (z : Point) (hz : z ∈ S) :
      (z.1:ℤ) = p.1 + (d:ℤ)*t z ∧ (z.2:ℤ) = p.2 + b*t z := by
    simpa [t,hz] using ((h z hz).2.2).choose_spec
  apply horizontal_mass hk hd hb hp S t (fun z hz => ⟨(h z hz).1.2,(h z hz).2.1⟩)
    (fun z hz => (ht z hz).1) (fun z hz => (ht z hz).2)
  intro z hz h0
  have hh := ht z hz
  simp [h0] at hh
  exact (h z hz).1.1 (Prod.ext hh.1 hh.2)

theorem dir_count {d : ℕ} (hd : 0 < d) : ((directions d).card:ℝ) ≤ 3*d := by
  have hsub : directions d ⊆ Icc (-(d:ℤ)) d :=
    (erase_subset ..).trans (filter_subset ..)
  have hc := card_le_card hsub
  rw [Int.card_Icc] at hc
  exact_mod_cast (show (directions d).card ≤ 3*d by omega)

noncomputable def K : ℝ := scale*(31/10)
noncomputable def E : ℝ := (541/5)*scale
noncomputable def error : ℝ := 3*(2*K*E+E^2)

noncomputable def squares (k : ℕ) (p : Point) : ℝ :=
  ∑ d ∈ Ioc 0 (6*k), ∑ b ∈ directions d, (mass k p d b)^2

theorem squares_horizontal {k : ℕ} (hk : 0 < k) {p : Point} (hp : p ∈ board (6*k)) :
    squares k p ≤ scale^2 * NoThreeInLineWavefront.signedDirectionSum
      (UniformDirections.g (mid (6*k) p.1) (mid (6*k) p.2) 0) (6*k) + error := by
  classical
  let f := UniformDirections.g (mid (6*k) p.1) (mid (6*k) p.2) 0
  have hsc : 0 ≤ scale := by norm_num [scale]
  have hr := NoThreeInLineWavefront.discrete_direction_square_error (6*k) (by omega)
    directions (mass k p) (leading k p) 3 K E (by dsimp [K]; positivity)
    (by dsimp [E]; positivity) (fun d hd => dir_count (mem_Ioc.mp hd).1)
  have hd := hr (by
    intro d hd b hb
    have hcap := chord_cap (mid (6*k) p.1) (mid (6*k) p.2)
      (radiusSq (mid (6*k) p.1) (mid (6*k) p.2)) ((b:ℝ)/d)
    exact ⟨sum_nonneg (fun z _ => weight_nonneg k z),mul_nonneg hsc hcap.1,
      mul_le_mul_of_nonneg_left hcap.2 hsc, by
        simpa [E] using mass_le hk (mem_Ioc.mp hd).1 hp (ne_of_mem_erase hb)⟩)
  apply hd.trans (add_le_add_left _ _)
  unfold NoThreeInLineWavefront.signedDirectionSum
  rw [mul_sum]
  apply sum_le_sum
  intro d hd
  let full := (Icc (-(d:ℤ)) d).filter (fun b => b.natAbs.Coprime d)
  calc
    _ ≤ ∑ b ∈ full, (leading k p d b / d)^2 :=
      sum_le_sum_of_subset_of_nonneg (erase_subset ..) (fun _ _ _ => sq_nonneg _)
    _ = _ := by
      rw [sum_div,mul_sum]
      apply sum_congr rfl
      intro z _
      simp [leading,UniformDirections.g,axisProfile]
      ring

theorem squares_two_axes {k : ℕ} (hk : 0 < k) {p : Point} (hp : p ∈ board (6*k)) :
    squares k p + squares k p.swap ≤
      scale^2 * (energy (mid (6*k) p.1) (mid (6*k) p.2) *
        (6/Real.pi^2*Real.log (6*(k:ℝ)))) + (2*error+scale^2*(2*(2*UniformDirections.C+UniformDirections.K))) := by
  have hs : p.swap ∈ board (6*k) := by simpa [board,and_comm] using hp
  have h₀ := squares_horizontal hk hp
  have h₁ := squares_horizontal hk hs
  let x := mid (6*k) p.1
  let y := mid (6*k) p.2
  have he : UniformDirections.g y x 0 = UniformDirections.g x y 1 := by
    funext u
    simp [UniformDirections.g,axisProfile,radiusSq,add_comm]
  change squares k p.swap ≤ scale^2*NoThreeInLineWavefront.signedDirectionSum (UniformDirections.g y x 0) (6*k) + error at h₁
  rw [he] at h₁
  have h := (abs_le.mp (UniformDirections.two_axes x y (6*k) (by omega))).2
  push_cast at h
  have hc := mul_le_mul_of_nonneg_left h (sq_nonneg scale)
  dsimp only [x,y] at *
  linarith

end Wavefront.GridDirectionalRisk
