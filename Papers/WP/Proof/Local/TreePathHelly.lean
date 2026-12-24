import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-! Finite Helly for genuine connected subtrees, obtained directly from
the intersection of the three simple paths joining three tree vertices. -/

noncomputable section
set_option autoImplicit false
universe u v

namespace WP.V5.Local.TreeActions

open Set SimpleGraph

variable {V : Type u} (G : SimpleGraph V) (hG : G.IsTree)

private theorem support_starts_at {x y : V} (p : G.Walk x y) :
    ∃ l : List V, p.support = x :: l := by
  cases p with
  | nil => exact ⟨[],rfl⟩
  | cons _ p => exact ⟨p.support,rfl⟩

private theorem idxOf_lt_of_mem_suffix {x y z w : V} (p : G.Walk x y) (hp : p.IsPath)
    [DecidableEq V] (hz : z ∈ p.support)
    (hw : w ∈ (p.dropUntil z hz).support) (hne : w ≠ z) :
    p.support.idxOf z < p.support.idxOf w := by
  obtain ⟨s,hs⟩ := p.support_dropUntil_suffix_support hz
  obtain ⟨l,hl⟩ := support_starts_at G (p.dropUntil z hz)
  rw [hl] at hs hw
  have hnodup := hp.support_nodup
  rw [←hs] at hnodup
  have hd := (List.nodup_append.mp hnodup).2.2
  have hzS : z ∉ s := fun h => hd z h z List.mem_cons_self rfl
  have hwS : w ∉ s := fun h => hd w h w hw rfl
  rw [←hs,List.idxOf_append_of_notMem hzS,List.idxOf_append_of_notMem hwS,
    List.idxOf_cons_self,List.idxOf_cons_ne _ hne.symm]
  omega

include hG in
/-- The actual unique simple paths along all three pairs have a common
vertex. The farthest common prefix vertex has disjoint outgoing suffixes. -/
theorem tree_three_path_median {x y z : V}
    (p : G.Walk x y) (q : G.Walk x z) (r : G.Walk y z)
    (hp : p.IsPath) (hq : q.IsPath) (hr : r.IsPath) :
    ∃ w, w ∈ p.support ∧ w ∈ q.support ∧ w ∈ r.support := by
  classical
  let S := p.support.toFinset ∩ q.support.toFinset
  have hS : S.Nonempty := ⟨x,by
    simp only [S,Finset.mem_inter,List.mem_toFinset]
    exact ⟨p.start_mem_support,q.start_mem_support⟩⟩
  obtain ⟨w,hw,hmax⟩ := S.exists_max_image (fun a => p.support.idxOf a) hS
  have hwP : w ∈ p.support := List.mem_toFinset.mp (Finset.mem_inter.mp hw).1
  have hwQ : w ∈ q.support := List.mem_toFinset.mp (Finset.mem_inter.mp hw).2
  let p' := p.dropUntil w hwP
  let q' := q.dropUntil w hwQ
  have hp' : p'.IsPath := hp.dropUntil hwP
  have hq' : q'.IsPath := hq.dropUntil hwQ
  have hOnly (v : V) (hvP : v ∈ p'.support) (hvQ : v ∈ q'.support) : v = w := by
    by_contra hn
    have hP := p.support_dropUntil_subset_support hwP hvP
    have hQ := q.support_dropUntil_subset_support hwQ hvQ
    have hV : v ∈ S := Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hP,List.mem_toFinset.mpr hQ⟩
    exact (not_lt_of_ge (hmax v hV)) (idxOf_lt_of_mem_suffix G p hp hwP hvP hn)
  let t := p'.reverse.append q'
  have ht : t.IsPath := by
    rw [Walk.isPath_def,show t.support = p'.reverse.support ++ q'.support.tail from Walk.support_append _ _]
    obtain ⟨a,ha⟩ := support_starts_at G q'
    have hn : (w :: a).Nodup := ha ▸ hq'.support_nodup
    refine hp'.reverse.support_nodup.append (by simpa only [ha,List.tail_cons] using
      (List.nodup_cons.mp hn).2) (List.disjoint_left.mpr ?_)
    intro v hv hvt
    have hvP : v ∈ p'.support := by simpa only [Walk.support_reverse,List.mem_reverse] using hv
    have hvA : v ∈ a := by simpa only [ha,List.tail_cons] using hvt
    have hvQ : v ∈ q'.support := ha.symm ▸ List.mem_cons_of_mem w hvA
    have he := hOnly v hvP hvQ
    exact (List.nodup_cons.mp hn).1 (he ▸ hvA)
  have he : t = r := (hG.existsUnique_path y z).unique ht hr
  refine ⟨w,hwP,hwQ,?_⟩
  rw [←he]
  exact (Walk.mem_support_append_iff _ _).mpr (Or.inr q'.start_mem_support)

include hG in
private theorem path_support_in_connected_induce (S : Set V) (hS : (G.induce S).Connected)
    {x y : V} (hx : x ∈ S) (hy : y ∈ S) (p : G.Walk x y) (hp : p.IsPath) :
    ∀ z ∈ p.support, z ∈ S := by
  classical
  obtain ⟨q⟩ := hS.preconnected ⟨x,hx⟩ ⟨y,hy⟩
  let emb : G.induce S →g G := ⟨Subtype.val,fun h => h⟩
  let t := (q.toPath : (G.induce S).Walk ⟨x,hx⟩ ⟨y,hy⟩).map emb
  have hei : Function.Injective emb := by
    change Function.Injective (Subtype.val : S → V)
    exact Subtype.val_injective
  have ht : t.IsPath := q.toPath.isPath.map hei
  have he : t = p := (hG.existsUnique_path x y).unique ht hp
  intro z hz
  rw [←he,show t.support = _ from Walk.support_map _ _] at hz
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hz
  exact a.property

include hG in
/-- Finite Helly for the actual connected induced subtrees of a tree. -/
theorem finite_subtree_helly_proved {ι : Type v} (I : Finset ι) (s : ι → Set V)
    (hconn : ∀ i ∈ I, (G.induce (s i)).Connected)
    (hpair : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → (s i ∩ s j).Nonempty) :
    ∃ v : V, ∀ i ∈ I, v ∈ s i := by
  classical
  revert hconn hpair
  refine Finset.strongInductionOn I (fun I ih hc hs => ?_)
  by_cases hzero : I = ∅
  · obtain ⟨v⟩ := hG.connected.nonempty
    exact ⟨v,by simp [hzero]⟩
  · have hpos := (Finset.nonempty_iff_ne_empty.mpr hzero).card_pos
    by_cases h1 : I.card = 1
    · obtain ⟨a,rfl⟩ := Finset.card_eq_one.mp h1
      obtain ⟨v⟩ := (hc a (Finset.mem_singleton_self a)).nonempty
      exact ⟨v.val,fun i hi => (Finset.mem_singleton.mp hi).symm ▸ v.property⟩
    · by_cases h2 : I.card = 2
      · obtain ⟨a,b,hn,rfl⟩ := Finset.card_eq_two.mp h2
        obtain ⟨v,hva,hvb⟩ := hs a (by simp) b (by simp) hn
        refine ⟨v,fun i hi => ?_⟩
        rcases Finset.mem_insert.mp hi with rfl | hi
        · exact hva
        · exact (Finset.mem_singleton.mp hi).symm ▸ hvb
      · have h3 : 3 ≤ I.card := by omega
        obtain ⟨a,ha⟩ := Finset.nonempty_iff_ne_empty.mpr hzero
        have hB : (I.erase a).Nonempty := Finset.card_pos.mp (by
          rw [Finset.card_erase_of_mem ha]; omega)
        obtain ⟨b,hb⟩ := hB
        have hC : ((I.erase a).erase b).Nonempty := Finset.card_pos.mp (by
          rw [Finset.card_erase_of_mem hb,Finset.card_erase_of_mem ha]; omega)
        obtain ⟨c,hc'⟩ := hC
        have hbI := (Finset.mem_erase.mp hb).2
        have hcI := (Finset.mem_erase.mp (Finset.mem_erase.mp hc').2).2
        have hBA := (Finset.mem_erase.mp hb).1
        have hCA := (Finset.mem_erase.mp (Finset.mem_erase.mp hc').2).1
        have hCB := (Finset.mem_erase.mp hc').1
        have hall (i : ι) (hi : i ∈ I) :
            ∃ v : V, ∀ j ∈ I.erase i, v ∈ s j :=
          ih _ (Finset.erase_ssubset hi)
            (fun j hj => hc j (Finset.mem_erase.mp hj).2)
            (fun j hj k hk hne => hs j (Finset.mem_erase.mp hj).2 k (Finset.mem_erase.mp hk).2 hne)
        obtain ⟨x,hx⟩ := hall a ha
        obtain ⟨y,hy⟩ := hall b hbI
        obtain ⟨z,hz⟩ := hall c hcI
        obtain ⟨p,hp,_⟩ := hG.existsUnique_path x y
        obtain ⟨q,hq,_⟩ := hG.existsUnique_path x z
        obtain ⟨r,hr,_⟩ := hG.existsUnique_path y z
        obtain ⟨w,hwp,hwq,hwr⟩ := tree_three_path_median G hG p q r hp hq hr
        refine ⟨w,fun i hi => ?_⟩
        by_cases hia : i = a
        · subst i
          exact path_support_in_connected_induce G hG (s a) (hc a ha)
            (hy a (Finset.mem_erase.mpr ⟨hBA.symm,ha⟩))
            (hz a (Finset.mem_erase.mpr ⟨hCA.symm,ha⟩)) r hr w hwr
        · by_cases hib : i = b
          · subst i
            exact path_support_in_connected_induce G hG (s b) (hc b hbI)
              (hx b (Finset.mem_erase.mpr ⟨hBA,hbI⟩))
              (hz b (Finset.mem_erase.mpr ⟨hCB.symm,hbI⟩)) q hq w hwq
          · exact path_support_in_connected_induce G hG (s i) (hc i hi)
              (hx i (Finset.mem_erase.mpr ⟨hia,hi⟩))
              (hy i (Finset.mem_erase.mpr ⟨hib,hi⟩)) p hp w hwp

end WP.V5.Local.TreeActions
