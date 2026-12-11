import Conjectures.NoThreeInLine.DensityGain.JointScanMixed

namespace Wavefront.JointScan.Mixed.Groups

open Finset
open scoped Classical

structure Tag where
  site : Point
  pick : Bool
  deriving DecidableEq

def ids (l : List Tag) := l.map Tag.site

noncomputable def eval (f : Tag → ℝ) : List Tag → ℝ
  | [] => 1
  | t::ts => f t * eval f ts

/-- Labels are read in their fixed within-group order, so only the first
occurrence of a site is charged its mass. Later trials use their chance
bound, later indicators use one. -/
noncomputable def extension (cap : Tag → ℝ) (mass : Point → ℝ) : Finset Point → List Tag → ℝ
  | _, [] => 1
  | old, t::ts => (if t.site ∈ old then cap t else mass t.site) *
      extension cap mass (insert t.site old) ts

private theorem eval_nonneg (f : Tag → ℝ) (l : List Tag) (h : ∀ t ∈ l, 0 ≤ f t) :
    0 ≤ eval f l := by
  induction l with
  | nil => exact zero_le_one
  | cons t ts ih =>
    exact mul_nonneg (h t (List.mem_cons_self ..)) (ih fun j hj => h j (List.mem_cons_of_mem _ hj))

/-- High moment of a sum of groups, with any mixture of probability and
selected-site labels, and old sites allowed across and within groups.
The only combinatorial input is a deterministic next-group cost bound. -/
theorem grouped_moment {A I : Type} [DecidableEq A] (T : Tree A) (D : Finset I)
    (ls : I → List Tag) (sites : Finset Point) (f : Tag → A → ℝ) (mass : Point → ℝ)
    (cap : Tag → ℝ) (k width : ℕ) {J G : ℝ} (hJ : 0 ≤ J) (hG : 0 ≤ G)
    (hsite : ∀ i ∈ D, ∀ t ∈ ls i, t.site ∈ sites)
    (hlen : ∀ i ∈ D, (ls i).length ≤ width) (hm : ∀ x ∈ sites, 0 ≤ mass x)
    (hcap : ∀ t, t.site ∈ sites → 0 ≤ cap t)
    (hf : ∀ o ∈ T.support id, ∀ t, t.site ∈ sites → 0 ≤ f t o ∧ f t o ≤ cap t)
    (base : ∀ l : List Tag, (∀ t ∈ l, t.site ∈ sites) → (ids l).Nodup → l.length ≤ width*k →
      T.expect (fun o => eval (fun t => f t o) l) ≤ J * eval (fun t => mass t.site) l)
    (cost : ∀ old ⊆ sites, old.card ≤ width*k →
      ∑ i ∈ D, extension cap mass old (ls i) ≤ G) :
    T.expect (fun o => (∑ i ∈ D, eval (fun t => f t o) (ls i))^k) ≤ J*G^k := by
  classical
  let y := fun o => ∑ i ∈ D, eval (fun t => f t o) (ls i)
  let data := fun o => eval (fun t => f t o)
  let weight := eval (fun t => mass t.site)
  have extend (r : ℕ) (l : List Tag) (hl : ∀ t ∈ l, t.site ∈ sites) (hnd : (ids l).Nodup)
      (hk : l.length + width*r ≤ width*k) :
      T.expect (fun o => data o l * y o ^ r) ≤ (J*weight l)*G^r := by
    induction r generalizing l with
    | zero => simpa [data,weight] using base l hl hnd (by omega)
    | succ r ih =>
      have branch (ts l : List Tag) (hts : ∀ t ∈ ts, t.site ∈ sites)
          (hl : ∀ t ∈ l, t.site ∈ sites) (hnd : (ids l).Nodup)
          (hsize : l.length+ts.length+width*r ≤ width*k) :
          T.expect (fun o => data o l * data o ts * y o ^ r) ≤
            (J*weight l)*G^r * extension cap mass (ids l).toFinset ts := by
        induction ts generalizing l with
        | nil =>
          simpa [data,eval,extension] using ih l hl hnd (by simpa using hsize)
        | cons t ts inner =>
          have ht := hts t (List.mem_cons_self ..)
          have htail (u) (hu : u ∈ ts) := hts u (List.mem_cons_of_mem _ hu)
          by_cases hold : t.site ∈ (ids l).toFinset
          · have hh := inner l htail hl hnd (by simp at hsize; omega)
            have ho := hcap t ht
            have hb : ∀ o ∈ T.support id, 0 ≤ data o l * data o ts * y o ^ r := by
              intro o oin
              have hn (l : List Tag) (h : ∀ t ∈ l, t.site ∈ sites) :
                  0 ≤ data o l := eval_nonneg _ _ fun t ht => (hf o oin t (h t ht)).1
              exact mul_nonneg (mul_nonneg (hn l hl) (hn ts htail))
                (pow_nonneg (sum_nonneg fun i hi => hn _ (hsite i hi)) _)
            calc
              _ ≤ T.expect (fun o => (data o l * data o ts * y o ^ r)*cap t) := by
                apply expect_mono_support
                intro o ho'
                change data o l * (f t o * data o ts) * y o ^ r ≤ _
                calc
                  _ = (data o l*data o ts*y o ^r) * f t o := by ring
                  _ ≤ _ := mul_le_mul_of_nonneg_left (hf o ho' t ht).2 (hb o ho')
              _ = T.expect (fun o => data o l * data o ts * y o ^ r)*cap t := T.expect_scale _ _
              _ ≤ _ := (mul_le_mul_of_nonneg_right hh ho).trans_eq (by simp [extension,hold]; ring)
          · have hnot : t.site ∉ ids l := by simpa using hold
            have nd : (ids (t::l)).Nodup := List.nodup_cons.mpr ⟨hnot,hnd⟩
            have hnew (u) (hx : u ∈ t::l) : u.site ∈ sites := by
              rcases List.mem_cons.mp hx with rfl|hx
              · exact ht
              · exact hl u hx
            have hh := inner (t::l) htail hnew nd (by simp at hsize ⊢; omega)
            have eqn : (fun o => data o l * data o (t::ts) * y o^r) =
                (fun o => data o (t::l)*data o ts*y o^r) := by
              funext o
              simp only [data,eval]; ring
            rw [eqn]
            refine hh.trans_eq ?_
            change t.site ∉ (l.map Tag.site).toFinset at hold
            simp only [extension,hold,ite_false,weight,eval,ids,List.map_cons,List.toFinset_cons]
            ring
      have hsum : (fun o => data o l*y o^(r+1)) =
          (fun o => ∑ i ∈ D, data o l * data o (ls i) * y o ^ r) := by
        funext o
        simp only [← sum_mul,← mul_sum,y,data,pow_succ]; ring
      rw [hsum,Tree.expect_sum]
      apply (sum_le_sum (fun i hi => branch (ls i) l (hsite i hi) hl hnd (by
        rw [Nat.mul_succ] at hk; have := hlen i hi; omega))).trans
      rw [←mul_sum]
      have hsub : (ids l).toFinset ⊆ sites := by
        intro x hx
        obtain ⟨t,ht,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
        exact hl t ht
      have hcard : (ids l).toFinset.card ≤ width*k := by
        have hlength : (ids l).length = l.length := List.length_map _
        rw [List.toFinset_card_of_nodup hnd,hlength]
        omega
      have hD : 0 ≤ (J*weight l)*G^r := mul_nonneg
        (mul_nonneg hJ (eval_nonneg _ _ fun x hx => hm x.site (hl x hx))) (pow_nonneg hG _)
      exact (mul_le_mul_of_nonneg_left (cost _ hsub hcard) hD).trans_eq (by
        rw [pow_succ]; ring)
  simpa [data,y,weight,eval] using extend k [] (by simp) (by simp [ids]) (by simp)

end Wavefront.JointScan.Mixed.Groups


