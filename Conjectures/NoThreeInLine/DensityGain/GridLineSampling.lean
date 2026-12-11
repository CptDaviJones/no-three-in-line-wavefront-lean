import Conjectures.NoThreeInLine.DensityGain.GridProfile

/-! Sampling both sides of any integer line through a fixed board point.
The point sets may include ties in the radial order. -/
namespace Wavefront.GridLineSampling
open JointScan GridProfile SweepApplication Slices ProfileCap Finset

def lattice (p : Point) (d : ℕ) (b t : ℤ) : Point :=
  (((p.1:ℤ)+d*t).toNat,((p.2:ℤ)+b*t).toNat)

theorem horizontal_mass {k d : ℕ} (hk : 0 < k) (hd : 0 < d) {b : ℤ} (hb : b ≠ 0)
    {p : Point} (hp : p ∈ board (6*k)) (S : Finset Point) (param : Point → ℤ)
    (hs : ∀ z ∈ S, z ∈ board (6*k) ∧ radiusKey (6*k) p ≤ radiusKey (6*k) z)
    (hx : ∀ z ∈ S, (z.1:ℤ) = p.1+(d:ℤ)*param z)
    (hy : ∀ z ∈ S, (z.2:ℤ) = p.2+b*param z)
    (hz : ∀ z ∈ S, param z ≠ 0) :
    (∑ z ∈ S, weight k z) ≤
      scale * profile (mid (6*k) p.1) (mid (6*k) p.2)
        (radiusSq (mid (6*k) p.1) (mid (6*k) p.2)) ((b:ℝ)/d) / d +
      (541/5)*scale/(6*(k:ℝ)) := by
  classical
  let R := S.filter fun z => 0 < param z
  let L := S.filter fun z => ¬0 < param z
  let pos := R.image param
  let neg := L.image fun z => -(param z)
  let n := 6*k
  let step : ℝ := d/(6*(k:ℝ))
  let m : ℝ := (b.natAbs:ℝ)/d
  let s := decide (b < 0)
  have hn : (0:ℝ) < 6*k := by positivity
  have hdr : (0:ℝ) < d := by exact_mod_cast hd
  have hbs : (0:ℝ) < b.natAbs := by exact_mod_cast Int.natAbs_pos.mpr hb
  have hpar (z : Point) (h : z ∈ S) : lattice p d b (param z) = z := by
    simp [lattice,← hx z h,← hy z h]
  have hpol (z : Point) (h : z ∈ S) :
      (z.1:ℝ) = p.1 + (d:ℝ)*(param z:ℝ) ∧ (z.2:ℝ) = p.2 + (b:ℝ)*(param z:ℝ) := by
    exact ⟨by exact_mod_cast hx z h,by exact_mod_cast hy z h⟩
  have hmid (z : Point) (h : z ∈ S) :
      mid n z.1 = mid n p.1 + (param z:ℝ)*step ∧
      mid n z.2 = mid n p.2 + (param z:ℝ)*step*((b:ℝ)/d) := by
    obtain ⟨h1,h2⟩ := hpol z h
    simp only [n,mid,Nat.cast_mul,Nat.cast_ofNat,step,h1,h2]
    constructor <;> field_simp <;> ring
  have hbound (z : Point) (h : z ∈ S) :
      -(1:ℝ) ≤ (param z:ℝ)*step ∧ (param z:ℝ)*step ≤ 1 := by
    have h1 : p.1 < 6*k := (show p.1 < 6*k ∧ p.2 < 6*k by simpa [board] using hp).1
    have h2 : z.1 < 6*k := (show z.1 < 6*k ∧ z.2 < 6*k by simpa [board] using (hs z h).1).1
    have hr1 : (p.1:ℝ) < 6*k := by exact_mod_cast h1
    have hr2 : (z.1:ℝ) < 6*k := by exact_mod_cast h2
    have hz0 : (0:ℝ) ≤ z.1 := by positivity
    have hp0 : (0:ℝ) ≤ p.1 := by positivity
    unfold step
    rw [← mul_div_assoc]
    constructor
    · apply (le_div_iff₀ hn).2
      linarith [(hpol z h).1,mul_comm (d:ℝ) (param z:ℝ)]
    · apply (div_le_iff₀ hn).2
      linarith [(hpol z h).1,mul_comm (d:ℝ) (param z:ℝ)]
  have hslope : Angular.signedSlope s m = (b:ℝ)/d := by
    dsimp [s,m,Angular.signedSlope]
    by_cases h : b < 0
    · have he : (b.natAbs:ℤ) = -b := by omega
      have hh := congrArg (fun z : ℤ => (z:ℝ)) he
      simp only [Int.cast_natCast,Int.cast_neg] at hh
      simp [h,hh,neg_div]
    · have he : (b.natAbs:ℤ) = b := by omega
      have hh := congrArg (fun z : ℤ => (z:ℝ)) he
      simp only [Int.cast_natCast] at hh
      simp [h,hh]
  have hsecond (u a : ℝ) : ahead s u (a*m) = u+a*((b:ℝ)/d) ∧
      ahead (!s) u (-(a*m)) = u+a*((b:ℝ)/d) := by
    rw [← hslope]
    cases s <;> simp [ahead,Angular.signedSlope] <;> ring
  have hpos : points_on_ray n p false s m step pos (lattice p d b) := by
    rintro j hj
    obtain ⟨z,hz',rfl⟩ := mem_image.mp hj
    obtain ⟨h,hh⟩ := mem_filter.mp hz'
    rw [hpar z h]
    have ht : (0:ℝ) < param z := by exact_mod_cast hh
    exact ⟨(hs z h).1,(hs z h).2,⟨mul_pos ht (div_pos hdr hn),(hbound z h).2⟩,
      (hmid z h).1,(hmid z h).2.trans (hsecond _ _).1.symm⟩
  have hneg : points_on_ray n p true (!s) m step neg (fun j => lattice p d b (-j)) := by
    rintro j hj
    obtain ⟨z,hz',rfl⟩ := mem_image.mp hj
    obtain ⟨h,hh⟩ := mem_filter.mp hz'
    simp only [neg_neg,hpar z h,Int.cast_neg,neg_mul]
    have ht : (param z:ℝ) < 0 := by exact_mod_cast lt_of_le_of_ne (le_of_not_gt hh) (hz z h)
    refine ⟨(hs z h).1,(hs z h).2,⟨neg_pos.mpr (mul_neg_of_neg_of_pos ht (div_pos hdr hn)),by linarith [(hbound z h).1]⟩,?_,?_⟩
    · simpa [ahead] using (hmid z h).1
    · exact (hmid z h).2.trans (hsecond _ _).2.symm
  have h := earlier_line_mass hk hd hp s (div_pos hbs hdr) pos neg _ _ hpos hneg
  rw [hslope] at h
  convert h using 1
  have hi {x y : Point} (hx' : x ∈ S) (hy' : y ∈ S) (he : param x = param y) : x = y := by
    rw [← hpar x hx',he,hpar y hy']
  rw [show (∑ j ∈ pos, weight k (lattice p d b j)) = ∑ z ∈ R, weight k z by
    dsimp only [pos]
    rw [sum_image (fun x hx' y hy' he => hi (mem_filter.mp hx').1 (mem_filter.mp hy').1 he)]
    exact sum_congr rfl fun z h => congrArg (weight k) (hpar z (mem_filter.mp h).1)]
  rw [show (∑ j ∈ neg, weight k (lattice p d b (-j))) = ∑ z ∈ L, weight k z by
    dsimp only [neg]
    rw [sum_image (fun x hx' y hy' he => hi (mem_filter.mp hx').1 (mem_filter.mp hy').1 (neg_inj.mp he))]
    exact sum_congr rfl fun z h => by rw [neg_neg,hpar z (mem_filter.mp h).1]]
  exact (sum_filter_add_sum_filter_not ..).symm

end Wavefront.GridLineSampling
