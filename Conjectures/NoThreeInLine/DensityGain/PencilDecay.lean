import Conjectures.NoThreeInLine.DensityGain.PencilOverlap

/-! A uniform power saving for the deterministic overlap of distinct
pencils, valid also for the finitely many old-label exceptions. -/
namespace Wavefront.JointScan.Paper.Pencils

open Finset

def overlapConstant (K : ℕ) : ℝ := (9+(K:ℝ))^2+480+8*K

theorem overlap_power (n K : ℕ) (hn : 0 < n) (v w : Point) (hv : v ∈ board n)
    (hw : w ∈ board n) (V W : Finset (ℤ × ℤ)) (hV : V.card ≤ K) (hW : W.card ≤ K) :
    (∑ x ∈ offLine n v w, charge V v x * charge W w x)/(n:ℝ) ≤
      overlapConstant K * (n:ℝ)^(-(1/10:ℝ)) := by
  let t := (n:ℝ)^(1/10:ℝ)
  let D := ⌊t^2⌋₊
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have ht : 1 ≤ t := Real.one_le_rpow hn' (by norm_num)
  have ht0 : 0 < t := by linarith
  have ht2 : 1 ≤ t^2 := one_le_pow₀ ht
  have ht4 : 1 ≤ t^4 := one_le_pow₀ ht
  have hDle : (D:ℝ) ≤ t^2 := Nat.floor_le (sq_nonneg _)
  have hDpos : 0 < D := Nat.floor_pos.mpr ht2
  have hD1 : 1 ≤ (D:ℝ) := by exact_mod_cast hDpos
  have hDlow : t^2 ≤ 2*(D:ℝ) := by linarith [Nat.lt_floor_add_one (t^2)]
  have hten : t^10 = (n:ℝ) := by
    rw [←Real.rpow_natCast,←Real.rpow_mul hp.le]
    norm_num
  have hlog := Real.log_le_sub_one_of_pos ht0
  change Real.log ((n:ℝ)^(1/10:ℝ)) ≤ t-1 at hlog
  rw [Real.log_rpow hp] at hlog
  have hH : (harmonic n:ℝ) ≤ 10*t := by linarith [harmonic_le_one_add_log n]
  have vK : (V.card:ℝ) ≤ K := by exact_mod_cast hV
  have wK : (W.card:ℝ) ≤ K := by exact_mod_cast hW
  have factor (U : Finset (ℤ × ℤ)) (hk : (U.card:ℝ) ≤ K) :
      (2*(D:ℝ)+1)^2+U.card ≤ (9+(K:ℝ))*t^4 := by
    have hs : 2*(D:ℝ)+1 ≤ 3*t^2 := by linarith
    have hsq := pow_le_pow_left₀ (by positivity) hs 2
    have hm := mul_le_mul_of_nonneg_left ht4 (Nat.cast_nonneg K : 0 ≤ (K:ℝ))
    nlinarith
  have hfirst := mul_le_mul (factor V vK) (factor W wK) (by positivity) (by positivity)
  have hs : ((V.card:ℝ)+W.card)*((n:ℝ)+1) ≤ 4*K*((n:ℝ)*t) := by
    have hk : (V.card:ℝ)+W.card ≤ 2*K := by linarith
    have hb := mul_le_mul hk (show (n:ℝ)+1 ≤ 2*n by linarith) (by positivity) (by positivity)
    have hnt : (n:ℝ) ≤ n*t := le_mul_of_one_le_right hp.le ht
    nlinarith [mul_le_mul_of_nonneg_left hnt (by positivity : 0 ≤ 4*(K:ℝ))]
  have hsecond : (24*(n:ℝ)*(harmonic n:ℝ)+((V.card:ℝ)+W.card)*((n:ℝ)+1))/(D:ℝ)
      ≤ (480+8*(K:ℝ))*t^9 := by
    apply (div_le_iff₀ (by exact_mod_cast hDpos : (0:ℝ)<D)).2
    have hHn := mul_le_mul_of_nonneg_left hH (by positivity : 0 ≤ 24*(n:ℝ))
    have hc := mul_le_mul_of_nonneg_left hDlow (by positivity : 0 ≤ (240+4*(K:ℝ))*t^9)
    rw [←hten] at hs hHn
    nlinarith
  have hmain := overlap n D hDpos v w hv hw V W
  push_cast at hmain
  have hs1 : ((2*(D:ℝ)+1)^2+V.card)*((2*(D:ℝ)+1)^2+W.card) ≤
      (9+(K:ℝ))^2*t^9 := by
    apply hfirst.trans
    have hpow : t^8 ≤ t^9 := pow_le_pow_right₀ ht (by omega)
    nlinarith [mul_le_mul_of_nonneg_left hpow (sq_nonneg (9+(K:ℝ)))]
  rw [Real.rpow_neg hp.le]
  change _ ≤ overlapConstant K * t⁻¹
  apply (div_le_iff₀ hp).2
  apply hmain.trans
  apply (add_le_add hs1 hsecond).trans
  rw [←hten,show t^10=t^9*t from pow_succ _ _,overlapConstant]
  field_simp
  <;> nlinarith

end Wavefront.JointScan.Paper.Pencils
