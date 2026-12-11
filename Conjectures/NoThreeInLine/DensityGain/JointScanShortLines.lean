import Conjectures.NoThreeInLine.DensityGain.JointScanRetirementRisk
import Conjectures.NoThreeInLine.DensityGain.JointScanLineMass

namespace Wavefront.JointScan.Paper

open Finset
open scoped Classical

private def g (v x : Point) := Int.gcd ((v.1:ℤ)-x.1) ((v.2:ℤ)-x.2)

/-- Signed primitive direction. Opposite directions may be counted twice. -/
def prim (v x : Point) : ℤ × ℤ :=
  (((v.1:ℤ)-x.1)/(g v x:ℤ), ((v.2:ℤ)-x.2)/(g v x:ℤ))

private theorem prim_rep (v x : Point) :
    (prim v x).1 * (g v x:ℤ) = (v.1:ℤ)-x.1 ∧
    (prim v x).2 * (g v x:ℤ) = (v.2:ℤ)-x.2 :=
  ⟨Int.ediv_mul_cancel (Int.gcd_dvd_left ..),Int.ediv_mul_cancel (Int.gcd_dvd_right ..)⟩

theorem prim_bound {v x : Point} (hn : v ≠ x) :
    max (prim v x).1.natAbs (prim v x).2.natAbs = lineHeight v x := by
  have hg : 0 < g v x := by
    by_contra! h
    have hh : Int.gcd ((v.1:ℤ)-x.1) ((v.2:ℤ)-x.2) = 0 := Nat.eq_zero_of_le_zero h
    have he := Int.gcd_eq_zero_iff.mp hh
    exact hn (Prod.ext (by omega) (by omega))
  change _ = max ((v.1:ℤ)-x.1).natAbs ((v.2:ℤ)-x.2).natAbs / g v x
  nth_rw 1 [← (prim_rep v x).1,← (prim_rep v x).2]
  simp only [Int.natAbs_mul,Int.natAbs_natCast,Nat.mul_max_mul_right]
  exact (Nat.mul_div_cancel _ hg).symm

theorem col_of_prim {v x w : Point} (h : prim v x = prim v w) : col v w x := by
  have hx := prim_rep v x
  rw [h] at hx
  have hw := prim_rep v w
  unfold col
  have hh : ((v.1:ℤ)-w.1)*((v.2:ℤ)-x.2) = ((v.2:ℤ)-w.2)*((v.1:ℤ)-x.1) := by
    rw [←hw.1,←hw.2,←hx.1,←hx.2];ring
  linear_combination hh

/-- At any cutoff D, the low-height sites through v are covered by at most
(2D+1)^2 carriers, each represented by two actual grid sites. -/
theorem small_cover (n H : ℕ) (v : Point) : ∃ A : Finset Point,
    A ⊆ board n ∧ (∀ w ∈ A, w ≠ v) ∧ A.card ≤ (2*H+1)^2 ∧
    ∀ x ∈ board n, x ≠ v → lineHeight v x ≤ H → ∃ w ∈ A, col v w x := by
  classical
  let S := (board n).filter (fun x => x ≠ v ∧ lineHeight v x ≤ H)
  let D := S.image (prim v)
  let R := Finset.Icc (-(H:ℤ)) (H:ℤ)
  have hD : D ⊆ R ×ˢ R := by
    intro d hd
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hd
    have hp := prim_bound (mem_filter.mp hx).2.1.symm
    have hr := (mem_filter.mp hx).2.2
    have ht : max (prim v x).1.natAbs (prim v x).2.natAbs ≤ H := hp.le.trans hr
    simp only [mem_product,R,mem_Icc]
    omega
  let rep (d : ℤ × ℤ) := if h : d ∈ D then (Finset.mem_image.mp h).choose else v
  have hre (d) (hd : d ∈ D) : rep d ∈ S ∧ prim v (rep d) = d := by
    simpa [rep,hd] using (Finset.mem_image.mp hd).choose_spec
  refine ⟨D.image rep,?_,?_,?_,?_⟩
  · intro w hw
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hw
    exact (mem_filter.mp (hre d hd).1).1
  · intro w hw
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hw
    exact (mem_filter.mp (hre d hd).1).2.1
  · calc
      _ ≤ D.card := card_image_le
      _ ≤ (R ×ˢ R).card := card_le_card hD
      _ = _ := by
        have hr : R.card = 2*H+1 := by simp [R,Int.card_Icc];omega
        rw [card_product,hr,pow_two]
  · intro x hx hn hh
    have hd : prim v x ∈ D := mem_image_of_mem _ (mem_filter.mpr ⟨hx,hn,hh⟩)
    exact ⟨rep (prim v x),mem_image_of_mem _ hd,col_of_prim (hre _ hd).2.symm⟩

private theorem short_le_sum {n H : ℕ} (v : Point) (A : Finset Point)
    (hcover : ∀ x ∈ board n, x ≠ v → lineHeight v x ≤ H → ∃ w ∈ A, col v w x)
    (past : List Visit) (hb : ∀ e ∈ past, e.point ∈ board n) (hp : valid past) :
    shortAt H v past ≤ ∑ w ∈ A, Mixed.total (Mixed.lineChance v w) past := by
  classical
  induction past with
  | nil => simp [shortAt,Mixed.total]
  | cons e past ih =>
    have ii := ih (fun i hi => hb i (List.mem_cons_of_mem _ hi)) ((valid_cons _ _).mp hp).2
    have hpos := (hp e (List.mem_cons_self ..)).1
    have hnn (w) (_ : w ∈ A) : 0 ≤ Mixed.lineChance v w past e.point e.chance := by
      unfold Mixed.lineChance;split <;> first | exact hpos | exact le_rfl
    by_cases hsk : e.result = .skipped
    · simpa only [shortAt,Mixed.total,hsk,ite_true,add_zero] using ii
    · have hi : shortCharge H v past e.point e.chance ≤ ∑ w ∈ A, Mixed.lineChance v w past e.point e.chance := by
        unfold shortCharge
        split
        next h =>
          obtain ⟨w,hw,hcol⟩ := hcover _ (hb _ (List.mem_cons_self ..)) h.1 h.2
          simpa only [Mixed.lineChance,ite_eq_left hcol] using Finset.single_le_sum hnn hw
        next => exact sum_nonneg hnn
      simpa only [shortAt,Mixed.total,hsk,ite_false,sum_add_distrib] using add_le_add ii hi

theorem short_budget {n H : ℕ} (v : Point) (past : List Visit)
    (hb : ∀ e ∈ past, e.point ∈ board n) (hp : valid past)
    (B : ℝ) (hB : 0 ≤ B)
    (hline : ∀ w ∈ board n, v ≠ w → Mixed.total (Mixed.lineChance v w) past ≤ B) :
    shortAt H v past ≤ ((2*H+1)^2:ℕ)*B := by
  obtain ⟨A,hA,hne,hcard,hcover⟩ := small_cover n H v
  apply (short_le_sum v A hcover past hb hp).trans
  have hs := sum_le_sum (fun w hw => hline w (hA hw) (hne _ hw).symm)
  simp only [sum_const,nsmul_eq_mul] at hs
  exact hs.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hB)

end Wavefront.JointScan.Paper
