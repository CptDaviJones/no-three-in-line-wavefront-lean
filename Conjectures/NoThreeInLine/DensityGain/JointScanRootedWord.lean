import Conjectures.NoThreeInLine.DensityGain.JointScanPairMoment
import Conjectures.NoThreeInLine.DensityGain.JointScanEarlierPairs

namespace Wavefront.JointScan.Mixed.Groups

open Finset
open scoped Classical

def newTags : Finset Point → List Tag → List Tag
  | _, [] => []
  | old, t::ts => if t.site ∈ old then newTags old ts else t :: newTags (insert t.site old) ts

theorem newTags_mem {l : List Tag} {old : Finset Point} {t : Tag} (h : t ∈ newTags old l) :
    t ∈ l ∧ t.site ∉ old := by
  induction l generalizing old with
  | nil => simp [newTags] at h
  | cons u us ih =>
    rw [newTags] at h
    split at h
    next hh =>
      have he := ih h
      exact ⟨List.mem_cons_of_mem _ he.1,he.2⟩
    next hh =>
      rcases List.mem_cons.mp h with rfl|h
      · exact ⟨List.mem_cons_self ..,hh⟩
      · have he := ih h
        exact ⟨List.mem_cons_of_mem _ he.1,fun hz => he.2 (mem_insert_of_mem hz)⟩

theorem newTags_nodup (l : List Tag) (old : Finset Point) : (ids (newTags old l)).Nodup := by
  induction l generalizing old with
  | nil => simp [newTags,ids]
  | cons t ts ih =>
    rw [newTags]
    split
    · exact ih _
    · apply List.nodup_cons.mpr
      refine ⟨?_,ih _⟩
      intro ht
      obtain ⟨z,hz,he⟩ := List.mem_map.mp ht
      exact (newTags_mem hz).2 (he ▸ mem_insert_self ..)

theorem newTags_length (l : List Tag) (old : Finset Point) : (newTags old l).length ≤ l.length := by
  induction l generalizing old with
  | nil => rfl
  | cons t ts ih =>
    rw [newTags]
    split
    · exact (ih _).trans (Nat.le_succ _)
    · exact Nat.succ_le_succ (ih _)

theorem newTags_mass (m : Point → ℝ) (l : List Tag) (old : Finset Point) :
    extension (fun _ => 1) m old l = eval (fun t => m t.site) (newTags old l) := by
  induction l generalizing old with
  | nil => rfl
  | cons t ts ih =>
    by_cases h : t.site ∈ old <;> simp [extension,newTags,h,ih,eval]

theorem newTags_product (m : Point → ℝ) (l : List Tag) (old : Finset Point) :
    extension (fun _ => 1) m old l = ∏ i ∈ (ids l).toFinset \ old, m i := by
  induction l generalizing old with
  | nil => simp [extension,ids]
  | cons t ts ih =>
    by_cases ht : t.site ∈ old
    · have he : (ids (t::ts)).toFinset \ old = (ids ts).toFinset \ old := by
        ext x; by_cases h : x=t.site <;> simp [ids,h,ht]
      simp [extension,ht,he,ih]
    · have he : (ids (t::ts)).toFinset \ old = insert t.site ((ids ts).toFinset \ insert t.site old) := by
        ext x; by_cases h : x=t.site <;> simp [ids,h,ht]
      simp [extension,ht,he,ih]

private theorem eval_nn (f : Tag → ℝ) (l : List Tag) (h : ∀ t ∈ l, 0 ≤ f t) : 0 ≤ eval f l := by
  induction l with
  | nil => exact zero_le_one
  | cons t ts ih => exact mul_nonneg (h _ (List.mem_cons_self ..)) (ih fun u hu => h _ (List.mem_cons_of_mem _ hu))

theorem eval_le_newTags (f : Tag → ℝ) (l : List Tag) (old : Finset Point)
    (h : ∀ t ∈ l, 0 ≤ f t ∧ f t ≤ 1) : eval f l ≤ eval f (newTags old l) := by
  induction l generalizing old with
  | nil => exact le_rfl
  | cons t ts ih =>
    have ht := h t (List.mem_cons_self ..)
    have htail (u) (hu : u ∈ ts) := h u (List.mem_cons_of_mem _ hu)
    rw [newTags,eval]
    split
    · have hn := eval_nn f ts (fun u hu => (htail u hu).1)
      simpa only [one_mul] using mul_le_mul ht.2 (ih old htail) hn zero_le_one
    · exact mul_le_mul_of_nonneg_left (ih _ htail) ht.1

noncomputable def rootedPay {n : ℕ} (P : Paper.Policy) (v : Point) (l : List Tag) (o : State n) : ℝ :=
  (Paper.ledger P v o.history).weight * eval (amplitude o.history) l

/-- Mixed-moment estimate with the extra unmasked, unretired factor Z_v.
Every site in the label list is distinct and different from v. -/
theorem rooted_distinct {n : ℕ} [DecidableEq (State n)] (ε : ℝ) (m : Point → ℝ)
    (small : Paper.Small (Paper.criterion n ε m) m n) (hm : ∀ i, 0 ≤ m i)
    (v : Point) (hv : v ∈ board n) (l : List Tag) (hl : ∀ t ∈ l, t.site ∈ board n)
    (hne : v ∉ ids l) (hnd : (ids l).Nodup) (r : ℕ) (hk : l.length ≤ r)
    (order : List Point) (hb : ∀ x ∈ order, x ∈ board n)
    (β B : ℝ) (hβ : 0 ≤ β ∧ β ≤ 1/2) (hB : 0 ≤ B)
    (hcap : ∀ x ∈ board n, m x * (Paper.criterion n ε m).limit ≤ β)
    (hline : ∀ a ∈ insert v (SiteSet l), ∀ b ∈ insert v (SiteSet l), a ≠ b →
      ∀ o : State n, Path (Paper.paperRule (Paper.criterion n ε m) m) order (initial n) o →
        total (lineChance a b) o.history ≤ B) :
    (scan (Paper.paperRule (Paper.criterion n ε m) m) order (initial n)).expect
      (rootedPay (Paper.criterion n ε m) v l) ≤
      Real.exp (4*((r+1).choose 2 : ℝ)*((n:ℝ)^(-ε/2)+β+B)) * eval (fun t => m t.site) l := by
  classical
  let P := Paper.criterion n ε m
  let T := scan (Paper.paperRule P m) order (initial n)
  let U := SiteSet l
  let V := Taken l
  have hr : v ∉ U := fun h => hne (List.mem_toFinset.mp h)
  have hU : U ⊆ board n := by
    intro x hx
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
    exact hl t ht
  have hVU : V ⊆ U := by
    intro x hx
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
    exact List.mem_toFinset.mpr (List.mem_map_of_mem (List.mem_filter.mp ht).1)
  by_cases hpos : ∀ t ∈ l, 0 < m t.site
  · have noMask : masked P (fun _ _ => false) = Paper.raw P := by funext i h x; simp [masked]
    have cor := criterion_moment ε m small hm (insert v U) U V (insert_subset hv hU)
      (fun i hi => by
        obtain ⟨t,ht,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (hVU hi))
        exact hpos t ht) (fun _ _ => false) (by simp) order hb β hβ.1 hβ.2 hcap
      (fun _ => true) (fun _ => B) (by simp) (fun a ha b hb' hn _ => hline a ha b hb' hn)
    change T.expect _ ≤ _
    have hcard : (insert v U).card ≤ r+1 := by
      rw [card_insert_of_notMem hr]
      have he : U.card = l.length := by
        change (ids l).toFinset.card = l.length
        rw [List.toFinset_card_of_nodup hnd];exact List.length_map _
      omega
    have hd := Nat.choose_le_choose 2 hcard
    have cc : 0 ≤ (n:ℝ)^(-ε/2)+β+B := add_nonneg (add_nonneg (Real.rpow_nonneg (by positivity) _) hβ.1) hB
    have hc : T.expect (fun o => terminal (insert v U) U V m (Paper.raw P) o.history) ≤
        Real.exp (4*((r+1).choose 2:ℝ)*((n:ℝ)^(-ε/2)+β+B)) := by
      rw [←noMask]
      apply cor.trans (Real.exp_le_exp.mpr ?_)
      simp only [ite_true,sum_const,card_powersetCard,nsmul_eq_mul]
      have hh := mul_le_mul_of_nonneg_right
        (show (((insert v U).card.choose 2:ℕ):ℝ) ≤ (r+1).choose 2 by exact_mod_cast hd) cc
      linarith
    have hw : 0 ≤ eval (fun t => m t.site) l := by
      rw [eval_sites _ m hnd];exact prod_nonneg fun i _ => hm i
    calc
      _ ≤ T.expect (fun o => terminal (insert v U) U V m (Paper.raw P) o.history * eval (fun t => m t.site) l) := by
        apply expect_mono_support
        intro o ho
        apply le_of_eq
        have path := path_of_support (Paper.paperRule P m) order (initial n) o ho
        let F := fun i => terminalObs U V m (Paper.raw P) i o.history
        have hf (t : Tag) (ht : t ∈ l) : amplitude o.history t = F t.site * m t.site := by
          have hmem : t.site ∈ U := List.mem_toFinset.mpr (List.mem_map_of_mem ht)
          have hiff := taken_iff hnd ht
          have hmne := (hpos t ht).ne'
          cases hp : t.pick
          · have hnot : t.site ∉ V := fun hh => (by simpa [hp] using hiff.mp hh : False)
            simp [amplitude,hp,F,terminal_chance (Paper.enabled P m) m (Paper.raw P) U V t.site
              hmem hnot hmne order o path,hmne]
          · simp [amplitude,hp,F,terminal_selection U V m (Paper.raw P) t.site (hiff.mpr hp),ite_mul,hmne]
        have hroot : terminalObs U V m (Paper.raw P) v o.history = (Paper.ledger P v o.history).weight := by
          have hnV : v ∉ V := fun h => hr (hVU h)
          simp [terminalObs,observable,hr,hnV,Paper.weight_eq]
        unfold rootedPay terminal
        rw [eval_congr _ _ _ hf,eval_mul,eval_sites _ F hnd,prod_insert hr,hroot]
        exact (mul_assoc ..).symm
      _ = T.expect (fun o => terminal (insert v U) U V m (Paper.raw P) o.history) * eval (fun t => m t.site) l :=
        T.expect_scale _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right hc hw
  · push Not at hpos
    obtain ⟨t,ht,hz⟩ := hpos
    have hm0 := le_antisymm hz (hm t.site)
    rw [eval_zero _ ht hm0,mul_zero]
    let f := fun o : State n => if t.site ∈ o.sites then (1:ℝ) else 0
    have hz : T.expect f = 0 := by
      change (scan (Paper.paperRule P m) order (initial n)).expect
        (fun o => if t.site ∈ o.sites then 1 else 0) = 0
      rw [←marginal_as_expect]
      change marginal (boardLaw (compensatedRule (Paper.enabled P m) m (Paper.raw P)) order) t.site = _
      rw [compensated_marginal];simp [hm0,Tree.expect_const]
    apply le_of_eq (null_payoff T f _ (fun o => by simp [f];split <;> norm_num) hz ?_)
    intro o ho hf
    have path := path_of_support (Paper.paperRule P m) order (initial n) o ho
    have hh := balance_on_path (Paper.enabled P m) m (Paper.raw P) t.site order o path
    have hnot : t.site ∉ o.sites := by simpa [f] using hf
    have hns : t.site ∉ Paper.selected o.history :=
      fun h => hnot ((Paper.terminal_coherent P m small order o path).selected_eq ▸ h)
    simp [hm0] at hh
    have he := eval_zero (amplitude o.history) ht (by simp [amplitude,hns,hh])
    simp [rootedPay,he]

theorem rooted_word {n : ℕ} [DecidableEq (State n)] (ε : ℝ) (m : Point → ℝ)
    (small : Paper.Small (Paper.criterion n ε m) m n) (hm : ∀ i, 0 ≤ m i)
    (v : Point) (hv : v ∈ board n) (l : List Tag) (hl : ∀ t ∈ l, t.site ∈ board n)
    (hne : v ∉ ids l) (r : ℕ) (hk : l.length ≤ r)
    (order : List Point) (hb : ∀ x ∈ order, x ∈ board n)
    (β B : ℝ) (hβ : 0 ≤ β ∧ β ≤ 1/2) (hB : 0 ≤ B)
    (hcap : ∀ x ∈ board n, m x * (Paper.criterion n ε m).limit ≤ β)
    (hline : ∀ a ∈ insert v (SiteSet l), ∀ b ∈ insert v (SiteSet l), a ≠ b →
      ∀ o : State n, Path (Paper.paperRule (Paper.criterion n ε m) m) order (initial n) o →
        total (lineChance a b) o.history ≤ B) :
    (scan (Paper.paperRule (Paper.criterion n ε m) m) order (initial n)).expect
      (rootedPay (Paper.criterion n ε m) v l) ≤
      Real.exp (4*((r+1).choose 2 : ℝ)*((n:ℝ)^(-ε/2)+β+B)) * extension (fun _ => 1) m ∅ l := by
  let l' := newTags ∅ l
  have hi : SiteSet l' ⊆ SiteSet l := by
    rintro x hx
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
    exact List.mem_toFinset.mpr (List.mem_map_of_mem (newTags_mem ht).1)
  have hz : v ∉ ids l' := fun hh => hne (List.mem_toFinset.mp (hi (List.mem_toFinset.mpr hh)))
  have hs := Finset.insert_subset_insert v hi
  have hd := rooted_distinct ε m small hm v hv l' (fun t ht => hl t (newTags_mem ht).1) hz
    (newTags_nodup l ∅) r ((newTags_length l ∅).trans hk) order hb β B hβ hB hcap
    (fun a ha b hb' => hline a (hs ha) b (hs hb'))
  rw [newTags_mass]
  apply le_trans _ hd
  apply expect_mono_support
  intro o ho
  have path := path_of_support (Paper.paperRule (Paper.criterion n ε m) m) order (initial n) o ho
  apply mul_le_mul_of_nonneg_left (eval_le_newTags _ _ _ ?_)
    (Paper.weight_nonneg _ _ _ (Paper.terminal_coherent _ _ small _ _ path).valid)
  intro t ht
  by_cases hp : t.pick = true
  · simp [amplitude,hp]; split <;> norm_num
  · have hh := probability_cap (Paper.criterion n ε m) m t.site β hβ.1 small.1
      ⟨hm _,hcap _ (hl t ht)⟩ order o path
    simpa [amplitude,hp] using And.intro hh.1 (hh.2.trans (by linarith [hβ.2] : β ≤ 1))

end Wavefront.JointScan.Mixed.Groups
