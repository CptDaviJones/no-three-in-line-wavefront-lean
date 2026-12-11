import Conjectures.NoThreeInLine.DensityGain.JointScanLineLimit

namespace Wavefront.JointScan.Paper

open Finset
open scoped Classical

def Ratios (H : ℕ) (v w : Point) (past : List Visit) : Prop :=
  let t := lineTrace H v w past
  let j := occupation v w past
  (lineHeight v w ≤ H → t.F * (2-t.S) = 2-(j:ℝ)) ∧
    (H < lineHeight v w → j < 2 → 1 ≤ t.S + 1/t.F)

private theorem affine_update {f s p b X A : ℝ} (hf : f ≠ 0) (hd : 1-b*p ≠ 0)
    (hprev : f*(2-s) = A) (ha : b*A = 1) :
    (f*((1-b*X)/(1-b*p)))*(2-(s+p/f)) = A-X := by
  calc
    _ = ((f*(2-s)-p)*(1-b*X))/(1-b*p) := by
      field_simp [hf,hd]; ring
    _ = _ := by
      rw [hprev,div_eq_iff hd]
      linear_combination (p-X)*ha

private theorem off_ratios (H : ℕ) (v w : Point) (e : Visit) (past : List Visit)
    (hf : e.result = .success → e.point ∉ selected past)
    (hh : ¬(e.result ≠ .skipped ∧ col v w e.point)) (h : Ratios H v w past) :
    Ratios H v w (e::past) := by
  have hno : ¬(e.result = .success ∧ col v w e.point) :=
    fun ht => hh ⟨by simp [ht.1],ht.2⟩
  have hj : occupation v w (e::past) = occupation v w past := by
    rw [occupation_cons _ _ _ _ hf,ite_eq_right hno,add_zero]
  have ht : lineTrace H v w (e::past) = lineTrace H v w past := by
    rw [lineTrace,ite_eq_right hh]
  simpa only [Ratios,ht,hj] using h

private theorem on_ratios (H : ℕ) (v w : Point) (e : Visit) (past : List Visit)
    (hf : e.result = .success → e.point ∉ selected past)
    (hg : Fresh past) (hhalf : Half past) (hp : 0 ≤ e.chance ∧ e.chance ≤ 1/2)
    (hh : e.result ≠ .skipped ∧ col v w e.point) (hj : occupation v w past < 2)
    (hprev : Ratios H v w past) : Ratios H v w (e::past) := by
  let j := occupation v w past
  let t := lineTrace H v w past
  let X : ℝ := if e.result = .success then 1 else 0
  let b : ℝ := if j = 0 then (if lineHeight v w ≤ H then 1/2 else 0) else 1
  have hj' : j = 0 ∨ j = 1 := by dsimp [j]; omega
  have hfpos : 0 < t.F := by
    obtain ⟨h0,h1⟩ := unsaturated_factor H v w past hg hhalf
    rcases hj' with hz|hz
    · exact lt_of_lt_of_le zero_lt_one (h0 hz)
    · exact lt_of_lt_of_le (by norm_num) (h1 hz)
  have hF : (lineTrace H v w (e::past)).F = t.F * factor b e := by
    rw [lineTrace,ite_eq_left hh]; simp only [hj,ite_true]; rfl
  have hS : (lineTrace H v w (e::past)).S = t.S + e.chance/t.F := by
    rw [lineTrace,ite_eq_left hh]
  have hcnt := occupation_cons v w e past hf
  have hnum : (occupation v w (e::past) : ℝ) = (j:ℝ) + X := by
    rw [hcnt,Nat.cast_add]
    by_cases hw : e.result = .success <;> simp [j,X,hw,hh.2]
  have hb : 0 ≤ b ∧ b ≤ 1 := by dsimp [b]; split_ifs <;> norm_num
  have hd : 1-b*e.chance ≠ 0 := by
    have h := mul_le_mul_of_nonneg_right hb.2 hp.1; linarith [hp.2]
  have hfac : factor b e = (1-b*X)/(1-b*e.chance) := by
    cases he : e.result with
    | skipped => exact (hh.1 he).elim
    | success | failure => simp [factor,X,he]
  constructor
  · intro hs
    rw [hF,hS,hnum,hfac]
    have ha : b*(2-(j:ℝ)) = 1 := by rcases hj' with hz|hz <;> norm_num [b,hz,hs]
    simpa only [sub_add_eq_sub_sub] using affine_update (X := X) hfpos.ne' hd (hprev.1 hs) ha
  · intro hl hnext
    rw [hF,hS]
    have hi := hprev.2 hl hj
    change 1 ≤ t.S + 1/t.F at hi
    rcases hj' with hz|ho
    · have hb0 : b = 0 := by simp [b,hz,hl.not_ge]
      rw [hb0,factor_zero,mul_one]
      linarith [div_nonneg hp.1 hfpos.le]
    · have hnot : e.result ≠ .success := by
        intro he
        have hj1 : occupation v w past = 1 := ho
        simp [he,hh.2,hj1] at hcnt
        omega
      have he : e.result = .failure := by
        cases he : e.result <;> simp_all
      have hb1 : b = 1 := by simp [b,ho]
      have hd' : 1-e.chance ≠ 0 := by linarith [hp.2]
      have heq : t.S+e.chance/t.F + 1/(t.F*factor b e) = t.S + 1/t.F := by
        rw [hb1]
        simp only [factor,he,one_mul]
        field_simp [hfpos.ne',hd']
        ring
      rwa [heq]

/-- In every actual history, short lines have F(2-S)=2-N and a long
unsaturated line has S+1/F≥1. -/
theorem line_ratios {n : ℕ} (P : Policy) (m : Point → ℝ) (v w : Point) (hn : v ≠ w)
    (hK : 1 < P.limit) (order : List Point) (hm : ∀ x ∈ order, 0 ≤ m x ∧ m x*P.limit ≤ 1/2)
    (o : State n) (path : Path (paperRule P m) order (initial n) o) :
    Ratios P.H v w o.history := by
  have run (order : List Point) (s o : State n) (path : Path (paperRule P m) order s o)
      (hm : ∀ x ∈ order, 0 ≤ m x ∧ m x*P.limit ≤ 1/2) (hf : Fresh s.history) (hp : Half s.history)
      (hs : Ratios P.H v w s.history) : Ratios P.H v w o.history := by
    induction path with
    | nil => exact hs
    | @cons x tail s s' o step rest ih =>
      have hmass := hm x (List.mem_cons_self ..)
      have htry (p : Chance) (hg : paperRule P m s x = some p) :
          0 ≤ p.val ∧ p.val ≤ 1/2 := ⟨p.property.1,paperRule_half P m hK hmass hg⟩
      have cb (p : Chance) (d : Decision) (hd : d ≠ .skipped) (hg : paperRule P m s x = some p) :
          Ratios P.H v w (⟨x,p.val,d⟩ :: s.history) := by
        have hnew : d = .success → x ∉ selected s.history := by
          intro _ hx
          have ht := (compensatedRule_some (enabled P m) m (raw P) hg).1
          simp [tried_of_mem_selected hx] at ht
        by_cases hc : col v w x
        · exact on_ratios _ _ _ _ _ hnew hf hp (htry p hg) ⟨hd,hc⟩
            (trial_unsaturated P m hn hc s p hg) hs
        · exact off_ratios _ _ _ _ _ hnew (fun h => hc h.2) hs
      apply ih (fun y hy => hm y (List.mem_cons_of_mem _ hy)) (path_fresh (.cons step (.nil _)) hf)
      · cases step with
        | skip => exact (half_cons _ _).mpr ⟨by norm_num,hp⟩
        | failure p hg | success p hg _ => exact (half_cons _ _).mpr ⟨htry p hg,hp⟩
      · cases step with
        | skip => exact off_ratios _ _ _ _ _ (by simp) (by simp) hs
        | failure p hg => exact cb p .failure (by decide) hg
        | success p hg _ => exact cb p .success (by decide) hg
  exact run order (initial n) o path hm trivial (by simp [initial,Half])
    (by norm_num [initial,Ratios,lineTrace,occupation,selected])

end Wavefront.JointScan.Paper
