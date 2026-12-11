import Conjectures.NoThreeInLine.DensityGain.JointScanGeometry

namespace Wavefront.JointScan.Paper

inductive Phase where
  | live | dead | retired | cancelled | finished
  deriving DecidableEq

structure Account where
  phase : Phase
  weight : ℝ

structure Policy where
  H : ℕ
  limit : ℝ
  cancel : List Visit → Bool

noncomputable def factor (b : ℝ) (e : Visit) : ℝ :=
  match e.result with
  | .skipped => 1
  | .failure => 1 / (1 - b*e.chance)
  | .success => (1-b) / (1 - b*e.chance)

theorem factor_zero (e : Visit) : factor 0 e = 1 := by cases h : e.result <;> simp [factor,h]

noncomputable def coef (P : Policy) (v : Point) (past : List Visit) (x : Point) (q : Phase) : ℝ :=
  if x = v ∨ tried v past = true then 0 else if q = .live then geom P.H v past x else 0

theorem coef_bounds (P : Policy) (v : Point) (past : List Visit) (x : Point) (q : Phase) :
    0 ≤ coef P v past x q ∧ coef P v past x q ≤ 1 := by
  unfold coef
  split_ifs <;> first | exact geom_bounds _ _ _ _ | norm_num

noncomputable def nextPhase (P : Policy) (v : Point) (e : Visit) (past : List Visit)
    (q : Phase) (w : ℝ) : Phase :=
  if q ≠ .live then q
  else if e.point = v ∧ e.result ≠ .skipped then .finished
  else if w = 0 then .dead
  else if P.limit ≤ w then .retired
  else if P.cancel (e :: past) then .cancelled else .live

noncomputable def ledger (P : Policy) (v : Point) : List Visit → Account
  | [] => ⟨.live,1⟩
  | e :: past =>
    let prev := ledger P v past
    let w := prev.weight * factor (coef P v past e.point prev.phase) e
    ⟨nextPhase P v e past prev.phase w,w⟩

noncomputable def raw (P : Policy) (v : Point) : Coeff := fun past x =>
  if (ledger P v past).phase = .live then geom P.H v past x else 0

theorem coef_eq (P : Policy) (v x : Point) (past : List Visit) :
    untilTrial (raw P) v past x = coef P v past x (ledger P v past).phase := rfl

theorem weight_eq (P : Policy) (v : Point) (past : List Visit) :
    stoppedWeight (untilTrial (raw P) v) past = (ledger P v past).weight := by
  induction past with
  | nil => rfl
  | cons e past ih =>
    rw [stoppedWeight,ih]
    rfl

def valid (past : List Visit) : Prop := ∀ e ∈ past, 0 ≤ e.chance ∧ e.chance ≤ 1

theorem valid_cons (e : Visit) (past : List Visit) :
    valid (e::past) ↔ (0 ≤ e.chance ∧ e.chance ≤ 1) ∧ valid past := by simp [valid]

theorem weight_nonneg (P : Policy) (v : Point) (past : List Visit) (hv : valid past) :
    0 ≤ (ledger P v past).weight := by
  induction past with
  | nil => exact zero_le_one
  | cons e past ih =>
    obtain ⟨he,hp⟩ := (valid_cons _ _).mp hv
    have hb := coef_bounds P v past e.point (ledger P v past).phase
    have hd := sub_nonneg.mpr (le_trans (mul_le_mul_of_nonneg_right hb.2 he.1)
      ((one_mul _).trans_le he.2))
    apply mul_nonneg (ih hp)
    cases h : e.result with
    | skipped => simp [factor,h]
    | failure => exact (show 0 ≤ factor _ e from by
        simpa only [factor,h] using (div_nonneg (zero_le_one : (0:ℝ) ≤ 1) hd))
    | success => simpa only [factor,h] using (div_nonneg (sub_nonneg.mpr hb.2) hd)

theorem live_step {P : Policy} {v : Point} {e : Visit} {past : List Visit}
    (h : (ledger P v (e::past)).phase = .live) :
    (ledger P v past).phase = .live ∧ (ledger P v (e::past)).weight ≠ 0 ∧
      (ledger P v (e::past)).weight < P.limit := by
  change nextPhase _ _ _ _ _ _ = _ at h
  unfold nextPhase at h
  split_ifs at h <;> simp_all [ledger]

theorem live_bounds {P : Policy} (hK : 1 < P.limit) {v : Point} {past : List Visit}
    (h : (ledger P v past).phase = .live) :
    (ledger P v past).weight < P.limit := by
  cases past with
  | nil => exact hK
  | cons e past => exact (live_step h).2.2

theorem live_unblocked (P : Policy) (v : Point) (past : List Visit)
    (h : (ledger P v past).phase = .live) (ht : tried v past = false) :
    ¬blocks (selected past) v := by
  induction past with
  | nil => simp [blocks,selected]
  | cons e past ih =>
    have hh := live_step h
    have hfalse : tried v past = false := by simpa [tried] using (Bool.or_eq_false_iff.mp ht).2
    have hu := ih hh.1 hfalse
    by_cases hs : e.result = .success
    · have hne : e.point ≠ v := by
        intro he; simp [tried,hs,he] at ht
      rw [selected,ite_eq_left hs]
      intro hb
      have hoc := occupied_of_new_block hb hu
      apply hh.2.1
      simp [ledger,coef,hne,hfalse,hh.1,geom,hoc,factor,hs]
    · simpa [selected,hs] using hu

theorem dead_zero (P : Policy) (v : Point) (past : List Visit)
    (h : (ledger P v past).phase = .dead) : (ledger P v past).weight = 0 := by
  induction past with
  | nil => contradiction
  | cons e past ih =>
    change nextPhase _ _ _ _ _ _ = _ at h
    unfold nextPhase at h
    split_ifs at h
    · simp [ledger,ih h]
    · assumption

theorem finished_tried (P : Policy) (v : Point) (past : List Visit)
    (h : (ledger P v past).phase = .finished) : tried v past = true := by
  induction past with
  | nil => contradiction
  | cons e past ih =>
    change nextPhase _ _ _ _ _ _ = _ at h
    unfold nextPhase at h
    split_ifs at h
    · simp [tried,ih h]
    · rename_i hown
      simp [tried,hown.1,hown.2]

theorem saturation (P : Policy) (v : Point) (past : List Visit)
    (hb : blocks (selected past) v) (ht : tried v past = false) :
    (ledger P v past).weight = 0 ∨ (ledger P v past).phase = .retired ∨
      (ledger P v past).phase = .cancelled := by
  cases h : (ledger P v past).phase with
  | live => exact (live_unblocked P v past h ht hb).elim
  | dead => exact Or.inl (dead_zero P v past h)
  | retired | cancelled => simp
  | finished => simp [finished_tried P v past h] at ht

end Wavefront.JointScan.Paper
