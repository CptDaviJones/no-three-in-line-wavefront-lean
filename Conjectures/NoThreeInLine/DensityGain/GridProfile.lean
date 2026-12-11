import Conjectures.NoThreeInLine.DensityGain.RaySamples
import Conjectures.NoThreeInLine.DensityGain.SweepApplication
import Conjectures.NoThreeInLine.DensityGain.ChordBridge

/-! The density and radial order at the midpoint of each actual grid
site, together with a discrete chord bound for the two ray directions. -/
namespace Wavefront.GridProfile
open NoThreeInLineWavefront ProfileCap Slices Angular JointScan SweepApplication
open RayGeometry ChordBridge Finset

noncomputable def mid (n i : ℕ) : ℝ := ((i:ℝ)+1/2)/n

theorem mid_band {k : ℕ} (hk : 0 < k) (i : Fin (6*k)) : band (cell i) (mid (6*k) i) := by
  have hmid : 0 ≤ 6*mid (6*k) i := by unfold mid; positivity
  have he : ⌊6*mid (6*k) i⌋₊ = (cell i).val := by
    simpa [mid] using midpoint_cell hk i
  have hf := (Nat.floor_eq_iff hmid).1 he
  exact ⟨by linarith [hf.1], by linarith [hf.2]⟩

theorem actual_mass {k : ℕ} (hk : 0 < k) {z : Point} (hz : z ∈ board (6*k)) :
    weight k z = SweepApplication.scale * density (mid (6*k) z.1) (mid (6*k) z.2)/(6*(k:ℝ)) := by
  have h : z.1 < 6*k ∧ z.2 < 6*k := by simpa [board] using hz
  rw [density_eq (mid_band hk ⟨z.1,h.1⟩) (mid_band hk ⟨z.2,h.2⟩)]
  simp [weight,h,siteMass]
  ring

theorem radius_key {n : ℕ} (hn : 0 < n) {z : Point} (hz : z ∈ board n) :
    (radiusKey n z:ℝ) = (2*(n:ℝ))^2 * radiusSq (mid n z.1) (mid n z.2) := by
  have h : z.1 < n ∧ z.2 < n := by simpa [board] using hz
  have h1 : 2*z.1+1 ≤ 2*n := by omega
  have h2 : 2*z.2+1 ≤ 2*n := by omega
  simp only [radiusKey,Nat.cast_add,Nat.cast_pow,Nat.cast_sub h1,Nat.cast_sub h2,
    Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,radiusSq,mid]
  field_simp

theorem earlier_radius {n : ℕ} (hn : 0 < n) {p q : Point} (hp : p ∈ board n) (hq : q ∈ board n)
    (ho : radiusKey n p ≤ radiusKey n q) :
    radiusSq (mid n p.1) (mid n p.2) ≤ radiusSq (mid n q.1) (mid n q.2) := by
  have hh : (radiusKey n p:ℝ) ≤ (radiusKey n q:ℝ) := by exact_mod_cast ho
  rw [radius_key hn hp,radius_key hn hq] at hh
  exact le_of_mul_le_mul_left hh (by positivity)

theorem chord_sample (x y m h : ℝ) (neg : Bool) (R L : Finset ℤ)
    (hm : 0 < m) (hh : 0 < h) (hr : ∀ z ∈ R, 0 < (z:ℝ)*h ∧ (z:ℝ)*h ≤ 1)
    (hl : ∀ z ∈ L, 0 < (z:ℝ)*h ∧ (z:ℝ)*h ≤ 1) :
    (∑ z ∈ R, rayValue false neg (reflCoord false x) (reflCoord neg y) m (z*h)) +
    (∑ z ∈ L, rayValue true (!neg) (reflCoord true x) (reflCoord (!neg) y) m (z*h)) ≤
      profile x y (radiusSq x y) (signedSlope neg m)/h + 541/5 := by
  have r := RaySamples.ray_sample_le false neg (reflCoord false x) (reflCoord neg y) m 0 h R hm hh
    (by simpa only [zero_add] using hr)
  have l := RaySamples.ray_sample_le true (!neg) (reflCoord true x) (reflCoord (!neg) y) m 0 h L hm hh
    (by simpa only [zero_add] using hl)
  simp only [zero_add] at r l
  rw [profile_eq_rays,add_div]
  unfold rayIntegralAt
  linarith

noncomputable def ahead (reverse : Bool) (x t : ℝ) : ℝ :=
  if reverse then x-t else x+t

theorem ray_as_density (r s : Bool) (x y m t : ℝ) :
    rayValue r s (reflCoord r x) (reflCoord s y) m t =
      if radiusSq x y ≤ radiusSq (ahead r x t) (ahead s y (t*m)) then
        density (ahead r x t) (ahead s y (t*m)) else 0 := by
  have hx : reflCoord r (reflCoord r x + t) = ahead r x t := by
    cases r <;> simp [reflCoord,ahead]; ring
  have hy : reflCoord s (reflCoord s y) + t*RayGeometry.slope s m = ahead s y (t*m) := by
    cases s <;> simp [reflCoord,ahead,RayGeometry.slope]; ring
  have hr : rootRadius r s (reflCoord r x) (reflCoord s y) = radiusSq x y := by
    cases r <;> cases s <;> simp [rootRadius,radiusSq,reflCoord]
  simp only [rayValue,field_eq_density,hx,hy,hr,radiusSq]
  split_ifs with hc
  · exact (ite_eq_left hc).symm
  · exact (ite_eq_right hc).symm

theorem sample_weight {k : ℕ} (hk : 0 < k) {p z : Point} (hp : p ∈ board (6*k))
    (hz : z ∈ board (6*k)) (ho : radiusKey (6*k) p ≤ radiusKey (6*k) z)
    (r s : Bool) (m t : ℝ) (hx : mid (6*k) z.1 = ahead r (mid (6*k) p.1) t)
    (hy : mid (6*k) z.2 = ahead s (mid (6*k) p.2) (t*m)) :
    weight k z = SweepApplication.scale/(6*(k:ℝ)) *
      rayValue r s (reflCoord r (mid (6*k) p.1)) (reflCoord s (mid (6*k) p.2)) m t := by
  rw [actual_mass hk hz,ray_as_density,← hx,← hy,ite_eq_left (earlier_radius (by omega) hp hz ho)]
  ring

def points_on_ray (n : ℕ) (p : Point) (r s : Bool) (m h : ℝ) (S : Finset ℤ) (z : ℤ → Point) : Prop :=
  ∀ j ∈ S, z j ∈ board n ∧ radiusKey n p ≤ radiusKey n (z j) ∧
    (0 < (j:ℝ)*h ∧ (j:ℝ)*h ≤ 1) ∧
    mid n (z j).1 = ahead r (mid n p.1) (j*h) ∧
    mid n (z j).2 = ahead s (mid n p.2) (j*h*m)

/-- The mass of any earlier grid sites on a line parametrized by the two
integer half-rays is bounded by the true chord over the dominant step
plus an explicit error independent of the direction and the root. -/
theorem earlier_line_mass {k d : ℕ} (hk : 0 < k) (hd : 0 < d) {p : Point}
    (hp : p ∈ board (6*k)) (neg : Bool) {m : ℝ} (hm : 0 < m)
    (R L : Finset ℤ) (right left : ℤ → Point)
    (hr : points_on_ray (6*k) p false neg m (d/(6*(k:ℝ))) R right)
    (hl : points_on_ray (6*k) p true (!neg) m (d/(6*(k:ℝ))) L left) :
    (∑ j ∈ R, weight k (right j)) + (∑ j ∈ L, weight k (left j)) ≤
      let x := mid (6*k) p.1
      let y := mid (6*k) p.2
      SweepApplication.scale * profile x y (radiusSq x y) (signedSlope neg m)/d +
        (541/5)*SweepApplication.scale/(6*(k:ℝ)) := by
  let x := mid (6*k) p.1
  let y := mid (6*k) p.2
  let h := (d:ℝ)/(6*(k:ℝ))
  let c := SweepApplication.scale/(6*(k:ℝ))
  have hsum (r s : Bool) (S : Finset ℤ) (z : ℤ → Point) (hs : points_on_ray (6*k) p r s m h S z) :
      (∑ j ∈ S, weight k (z j)) = c*∑ j ∈ S, rayValue r s (reflCoord r x) (reflCoord s y) m (j*h) := by
    rw [mul_sum]
    exact sum_congr rfl fun j hj => sample_weight hk hp (hs j hj).1 (hs j hj).2.1 r s m _
      (hs j hj).2.2.2.1 (hs j hj).2.2.2.2
  rw [hsum false neg R right hr,hsum true (!neg) L left hl,← mul_add]
  have hch := chord_sample x y m h neg R L hm (by dsimp [h]; positivity)
    (fun j hj => (hr j hj).2.2.1) (fun j hj => (hl j hj).2.2.1)
  apply (mul_le_mul_of_nonneg_left hch (by dsimp [c,SweepApplication.scale]; positivity)).trans_eq
  dsimp only [c,h,x,y]
  field_simp

end Wavefront.GridProfile
