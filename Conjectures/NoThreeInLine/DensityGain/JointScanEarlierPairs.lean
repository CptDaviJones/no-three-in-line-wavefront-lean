import Conjectures.NoThreeInLine.DensityGain.JointScanRetirementRisk
import Conjectures.NoThreeInLine.DensityGain.PairFamilyBound

namespace Wavefront.JointScan.Paper

open Finset
open scoped Classical

def before (v : Point) : List Point → List Point
  | [] => []
  | x :: t => if x = v then [] else x :: before v t

noncomputable def orderedPairs (v : Point) : List Point → Finset (Point × Point)
  | [] => ∅
  | j :: t => ({j} ×ˢ t.toFinset.filter (col v j)) ∪ orderedPairs v t

noncomputable def priorPairs (l : List Point) (v : Point) := orderedPairs v (before v l)

theorem before_of_notMem {v : Point} {l : List Point} (h : v ∉ l) : before v l = l := by
  induction l with
  | nil => rfl
  | cons x t ih =>
    have hn : x ≠ v := fun e => h (by simp [e])
    simp [before,hn,ih (fun hv => h (List.mem_cons_of_mem _ hv))]

theorem before_append_of_mem {v : Point} {l : List Point} (h : v ∈ l) (t : List Point) :
    before v (l++t) = before v l := by
  induction l with
  | nil => simp at h
  | cons x l ih =>
    by_cases hn : x = v
    · simp [before,hn]
    · simp [before,hn,ih ((List.mem_cons.mp h).resolve_left (Ne.symm hn))]

theorem before_split {v : Point} {l : List Point} (h : v ∉ l) (tail : List Point) :
    before v (l++v::tail) = l := by
  induction l with
  | nil => simp [before]
  | cons x l ih =>
    have hn : x ≠ v := fun e => h (by simp [e])
    simp [before,hn,ih (fun hh => h (List.mem_cons_of_mem _ hh))]

private theorem mem_before {v x : Point} {l : List Point} (h : x ∈ before v l) : x ∈ l := by
  induction l with
  | nil => simp [before] at h
  | cons a t ih =>
    by_cases ha : a = v
    · simp [before,ha] at h
    · simp only [before,ha,ite_false,List.mem_cons] at h
      exact h.elim (fun h => h ▸ List.mem_cons_self ..) (fun h => List.mem_cons_of_mem _ (ih h))

theorem ordered_endpoints (v : Point) (l : List Point) (a b : Point)
    (h : (a,b) ∈ orderedPairs v l) : a ∈ l ∧ b ∈ l ∧ col v a b := by
  induction l with
  | nil => simp [orderedPairs] at h
  | cons x t ih =>
    rcases mem_union.mp h with hg | hg
    · obtain ⟨ha,hb⟩ := mem_product.mp hg
      obtain rfl : a = x := mem_singleton.mp ha
      have hy := mem_filter.mp hb
      exact ⟨List.mem_cons_self ..,List.mem_cons_of_mem _ (List.mem_toFinset.mp hy.1),hy.2⟩
    · obtain ⟨ha,hb,hc⟩ := ih hg
      exact ⟨List.mem_cons_of_mem _ ha,List.mem_cons_of_mem _ hb,hc⟩

theorem prior_endpoints (l : List Point) (v a b : Point) (h : (a,b) ∈ priorPairs l v) :
    a ∈ l ∧ b ∈ l ∧ col v a b := by
  obtain ⟨ha,hb,hc⟩ := ordered_endpoints v _ a b h
  exact ⟨mem_before ha,mem_before hb,hc⟩

theorem before_eq_take (v : Point) (l : List Point) : before v l = l.take (l.idxOf v) := by
  induction l with
  | nil => rfl
  | cons x t ih =>
    by_cases h : x = v
    · subst x; simp [before]
    · simp [before,h,List.idxOf_cons_ne t h,ih]

theorem ordered_indices (v : Point) (l : List Point) (hn : l.Nodup) {a b : Point}
    (h : (a,b) ∈ orderedPairs v l) : l.idxOf a < l.idxOf b := by
  induction l with
  | nil => simp [orderedPairs] at h
  | cons x t ih =>
    have hnot := (List.nodup_cons.mp hn).1
    rcases mem_union.mp h with hg|hg
    · obtain ⟨hx,hy⟩ := mem_product.mp hg
      obtain rfl : a = x := mem_singleton.mp hx
      have hb := List.mem_toFinset.mp (mem_filter.mp hy).1
      have hxb : a ≠ b := fun he => hnot (he ▸ hb)
      simp [List.idxOf_cons_ne t hxb]
    · have he := ordered_endpoints v t a b hg
      have hxa : x ≠ a := fun h => hnot (h ▸ he.1)
      have hxb : x ≠ b := fun h => hnot (h ▸ he.2.1)
      simpa only [List.idxOf_cons_ne t hxa,List.idxOf_cons_ne t hxb,Nat.succ_lt_succ_iff]
        using ih hn.of_cons hg

theorem prior_indices (v : Point) (l : List Point) (hn : l.Nodup) {a b : Point}
    (h : (a,b) ∈ priorPairs l v) : l.idxOf a < l.idxOf b ∧ l.idxOf b < l.idxOf v := by
  have hi := ordered_endpoints v (before v l) a b h
  have hh : before v l <+: l := by rw [before_eq_take];exact List.take_prefix ..
  have hlen : (before v l).length = l.idxOf v := by
    rw [before_eq_take,List.length_take,Nat.min_eq_left List.idxOf_le_length]
  have ho := ordered_indices v (before v l) (hn.sublist hh.sublist) h
  rw [← hh.idxOf_eq_of_mem hi.1, ← hh.idxOf_eq_of_mem hi.2.1]
  exact ⟨ho,hlen ▸ List.idxOf_lt_length_of_mem hi.2.1⟩

theorem prior_distinct (v : Point) (l : List Point) (hn : l.Nodup) {a b : Point}
    (h : (a,b) ∈ priorPairs l v) : a ≠ b ∧ a ≠ v ∧ b ≠ v := by
  obtain ⟨h₁,h₂⟩ := prior_indices v l hn h
  exact ⟨fun h => h₁.ne (congrArg (fun x => l.idxOf x) h),fun h => (h₁.trans h₂).ne (congrArg (fun x => l.idxOf x) h),
    fun h => h₂.ne (congrArg (fun x => l.idxOf x) h)⟩

theorem ordered_snoc (v x : Point) (l : List Point) :
    orderedPairs v (l++[x]) = orderedPairs v l ∪
      ((l.toFinset.filter (fun j => col v j x)) ×ˢ {x}) := by
  induction l with
  | nil => simp [orderedPairs]
  | cons j t ih =>
    ext ⟨a,b⟩
    simp only [List.cons_append,orderedPairs,ih,mem_union,mem_product,mem_singleton,
      mem_filter,List.mem_toFinset,List.mem_append,List.mem_cons]
    by_cases h : a = j <;> by_cases h' : b = x <;> simp_all
    tauto

theorem prior_snoc (v x : Point) (l : List Point) : priorPairs (l++[x]) v = priorPairs l v ∪
    (if x ≠ v ∧ v ∉ l then (l.toFinset.filter (fun j => col v j x)) ×ˢ {x} else ∅) := by
  unfold priorPairs
  by_cases hv : v ∈ l
  · simp [before_append_of_mem hv,hv]
  · by_cases hx : x = v
    · subst x
      simp [before_split hv,before_of_notMem hv]
    · have hnot : v ∉ l++[x] := by simp [hv,Ne.symm hx]
      simp [hv,hx,before_of_notMem hnot,before_of_notMem hv,ordered_snoc]

theorem ordered_mass (m : Point → ℝ) (v : Point) (l : List Point) (hn : l.Nodup) :
    (∑ e ∈ orderedPairs v l, m e.1*m e.2) = PairFamilyBound.pairMass v m l := by
  induction l with
  | nil => simp [orderedPairs,PairFamilyBound.pairMass]
  | cons x t ih =>
    have hf := (List.nodup_cons.mp hn).1
    have hd : Disjoint ({x} ×ˢ t.toFinset.filter (col v x)) (orderedPairs v t) := by
      rw [disjoint_left]
      rintro ⟨a,b⟩ ha hb
      exact hf ((mem_singleton.mp (mem_product.mp ha).1) ▸ (ordered_endpoints v t a b hb).1)
    rw [orderedPairs,sum_union hd,ih hn.of_cons,PairFamilyBound.pairMass,sum_product]
    simp only [sum_singleton]
    rw [← mul_sum]
    congr 2
    unfold PairFamilyBound.partners
    rw [←List.sum_toFinset _ hn.of_cons,sum_filter]

theorem prior_mass_eq {m : Point → ℝ} {v : Point} {l tail : List Point}
    (hn : (l++v::tail).Nodup) :
    (∑ e ∈ priorPairs (l++v::tail) v, m e.1*m e.2) = PairFamilyBound.pairMass v m l := by
  have hl := List.nodup_append.mp hn
  have hv : v ∉ l := fun h => hl.2.2 _ h _ (by simp) rfl
  simpa only [priorPairs,before_split hv] using ordered_mass m v l hl.1

private theorem selected_seen {x : Point} {past : List Visit} (hx : x ∈ selected past) :
    x ∈ past.map Visit.point := by
  induction past with
  | nil => simp [selected] at hx
  | cons e past ih =>
    by_cases he : e.result = .success
    · rw [selected,ite_eq_left he] at hx
      exact List.mem_cons.mpr ((mem_insert.mp hx).imp_right ih)
    · rw [selected,ite_eq_right he] at hx
      exact List.mem_cons_of_mem _ (ih hx)

private theorem chance_zero {x : Point} {past : List Visit} (hx : x ∉ past.map Visit.point) :
    chances x past = 0 := by
  unfold chances
  apply List.sum_eq_zero
  intro a ha
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp ha
  have hne : x ≠ e.point := fun h => hx (h ▸ List.mem_map_of_mem (f:=Visit.point) he)
  exact ite_eq_right hne

def skippedZero (past : List Visit) : Prop := ∀ e ∈ past, e.result = .skipped → e.chance = 0

private noncomputable def term (past : List Visit) (e : Point × Point) : ℝ :=
  (if e.1 ∈ selected past then 1 else 0)*chances e.2 past

private theorem same_term (e : Visit) (past : List Visit) (a b : Point)
    (ha : a ≠ e.point) (hb : b ≠ e.point) : term (e::past) (a,b) = term past (a,b) := by
  by_cases he : e.result = .success <;> simp [term,selected,chances,he,ha,hb]

private theorem incoming_sum (v : Point) (e : Visit) (past : List Visit)
    (hx : e.point ∉ past.map Visit.point) :
    (∑ q ∈ (((past.map Visit.point).toFinset.filter (fun j => col v j e.point)) ×ˢ {e.point}),
      term (e::past) q) = e.chance*(occupation v e.point past : ℝ) := by
  classical
  let S := (past.map Visit.point).toFinset.filter (fun j => col v j e.point)
  have hcnt : S.filter (fun j => j ∈ selected past) = (selected past).filter (col v e.point) := by
    ext j
    simp only [S,mem_filter,List.mem_toFinset]
    exact ⟨fun h => ⟨h.2,col_swap h.1.2⟩,fun h => ⟨⟨selected_seen h.1,col_swap h.2⟩,h.1⟩⟩
  rw [sum_product]
  simp only [sum_singleton]
  calc
    _ = ∑ j ∈ S, (if j ∈ selected past then 1 else 0)*e.chance := by
      apply sum_congr rfl
      intro j hj
      have hne : j ≠ e.point := fun h => hx (h ▸ (List.mem_toFinset.mp (mem_filter.mp hj).1))
      have hcx : chances e.point (e::past) = e.chance := by
        simp only [chances,List.map_cons,List.sum_cons,ite_true]
        change e.chance + chances e.point past = e.chance
        rw [chance_zero hx,add_zero]
      by_cases he : e.result = .success <;> simp [term,hcx,selected,he,hne]
    _ = _ := by
      rw [←sum_mul,mul_comm]
      congr 1
      unfold occupation
      rw [←hcnt]
      simp only [←Finset.sum_filter,sum_const,nsmul_eq_mul,mul_one]

theorem risk_history_pairs (v : Point) (past : List Visit)
    (hn : (past.map Visit.point).Nodup) (hz : skippedZero past) :
    riskAt v past = ∑ q ∈ priorPairs (past.map Visit.point).reverse v, term past q := by
  induction past with
  | nil => simp [riskAt,Mixed.total,priorPairs,before,orderedPairs]
  | cons e past ih =>
    have hx : e.point ∉ past.map Visit.point := (List.nodup_cons.mp hn).1
    have hi := ih hn.of_cons (fun d hd => hz d (List.mem_cons_of_mem _ hd))
    let l := (past.map Visit.point).reverse
    have hold : (∑ q ∈ priorPairs l v, term (e::past) q) = riskAt v past := by
      rw [hi]
      apply sum_congr rfl
      rintro ⟨a,b⟩ hq
      have he := prior_endpoints l v a b hq
      exact same_term _ _ _ _ (fun h => hx (h ▸ (List.mem_reverse.mp he.1)))
        (fun h => hx (h ▸ (List.mem_reverse.mp he.2.1)))
    simp only [List.map_cons,List.reverse_cons,prior_snoc]
    change _ = ∑ q ∈ priorPairs l v ∪ _, term (e::past) q
    by_cases h : e.point ≠ v ∧ v ∉ l
    · rw [ite_eq_left h]
      have hd : Disjoint (priorPairs l v) ((l.toFinset.filter (fun j => col v j e.point)) ×ˢ {e.point}) := by
        rw [disjoint_left]
        rintro ⟨a,b⟩ h₁ h₂
        have he := mem_singleton.mp (mem_product.mp h₂).2
        exact hx (he ▸ (List.mem_reverse.mp (prior_endpoints l v a b h₁).2.1))
      rw [sum_union hd,hold]
      have hv : v ∉ past.map Visit.point := by simpa [l] using h.2
      have hnew := incoming_sum v e past hx
      simp only [l,List.toFinset_reverse] at *
      rw [hnew]
      by_cases hsk : e.result = .skipped
      · simp [riskAt,Mixed.total,hsk,hz e (List.mem_cons_self ..) hsk]
      · simp [riskAt,Mixed.total,hsk,pairRiskCharge,h.1,hv]
    · rw [ite_eq_right h,union_empty,hold]
      have hg : ¬(e.point ≠ v ∧ v ∉ past.map Visit.point) := by simpa [l] using h
      have he : pairRiskCharge v past e.point e.chance = 0 := by rw [pairRiskCharge,ite_eq_right hg]
      simp [riskAt,Mixed.total,he]

theorem risk_on_path {n : ℕ} (rule : Rule n) (v : Point) (order : List Point)
    (hn : order.Nodup) (o : State n) (path : Path rule order (initial n) o) :
    riskAt v o.history = ∑ q ∈ priorPairs order v, (if q.1 ∈ o.sites then (1:ℝ) else 0)*chances q.2 o.history := by
  have hpts : o.history.map Visit.point = order.reverse := by simpa [initial] using path.history_points
  have hi : skippedZero o.history ∧ o.sites = selected o.history := by
    apply path.invariant (P:=fun s => skippedZero s.history ∧ s.sites = selected s.history)
      (by simp [skippedZero,initial,selected])
    intro x s s' he hs
    cases he with
    | skip | failure | success =>
      constructor
      · simpa [skippedZero] using hs.1
      · simp [selected,hs.2]
  have hh := risk_history_pairs v o.history (by simpa [hpts] using hn) hi.1
  simpa [hpts,term,hi.2] using hh

end Wavefront.JointScan.Paper
