import Papers.WP.Proof.Local.CutSlot.Edges

noncomputable section
set_option autoImplicit false
open scoped BigOperators
namespace WP.V5.Local.CutSlot
open WP.External
variable {n r k : ℕ} (D : MulticurveCutData n r) (c : Fin D.components)
  (lab : Fin k ≃ CarrierSide D c)

include lab

lemma incident_edge_count_le (hStar : ∀ e : Fin r, ∃ b : Fin 2, D.edgeVertex (e,b)=c) : r ≤ k := by
  choose b hb using hStar
  let f : Fin r → Fin k := fun e => lab.symm ⟨(e,b e),hb e⟩
  have hi : Function.Injective f := by
    intro e f' he
    have h := congrArg (fun i => (lab i).val.1) he
    simpa only [f,Equiv.apply_symm_apply] using h
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f hi

lemma outside_slot_of_adjacent
    (hStar : ∀ e : Fin r, ∃ b : Fin 2, D.edgeVertex (e,b)=c)
    (u v : Fin D.components) (hv : v ≠ c)
    (ha : D.AdjacentWithin Finset.univ u v) : ∃ i : Fin k, oppositeVertex D c lab i=v := by
  obtain ⟨_,_,e,he | he⟩ := ha
  · obtain ⟨b,hb⟩ := hStar e
    fin_cases b
    · refine ⟨lab.symm ⟨(e,0),hb⟩,?_⟩
      simpa only [oppositeVertex,Equiv.apply_symm_apply,show (0 : Fin 2).rev=1 from rfl] using he.2
    · exact False.elim (hv (he.2.symm.trans hb))
  · obtain ⟨b,hb⟩ := hStar e
    fin_cases b
    · exact False.elim (hv (he.2.symm.trans hb))
    · refine ⟨lab.symm ⟨(e,1),hb⟩,?_⟩
      simpa only [oppositeVertex,Equiv.apply_symm_apply,show (1 : Fin 2).rev=0 from rfl] using he.2

lemma outside_slot_exists
    (hStar : ∀ e : Fin r, ∃ b : Fin 2, D.edgeVertex (e,b)=c)
    (hConnected : D.ConnectedWithin Finset.univ) (v : Fin D.components) (hv : v ≠ c) :
    ∃ i : Fin k, oppositeVertex D c lab i=v := by
  have hp := hConnected.2 c (Finset.mem_univ c) v (Finset.mem_univ v)
  cases hp with
  | refl => exact False.elim (hv rfl)
  | tail hp ha => exact outside_slot_of_adjacent D c lab hStar _ _ hv ha

lemma outsideVertices_eq
    (hStar : ∀ e : Fin r, ∃ b : Fin 2, D.edgeVertex (e,b)=c)
    (hConnected : D.ConnectedWithin Finset.univ) :
    outsideVertices D c lab=Finset.univ.erase c := by
  ext v
  simp only [mem_outsideVertices,Finset.mem_erase,Finset.mem_univ,and_true]
  constructor
  · exact fun h => h.1
  · intro hv
    obtain ⟨i,hi⟩ := outside_slot_exists D c lab hStar hConnected v hv
    exact ⟨hv,i,(mem_outerFiber D c lab v i).mpr hi⟩

/-- The source large-genus proviso produces an actual exterior side. It is
NOT assumed for arbitrary small finite surfaces or every carrier. -/
lemma exterior_of_large_genus
    (hStar : ∀ e : Fin r, ∃ b : Fin 2, D.edgeVertex (e,b)=c)
    (hConnected : D.ConnectedWithin Finset.univ) (g : ℕ)
    (hEuler : (∑ v : Fin D.components, D.genus v)+r+1=g+D.components)
    (hLarge : D.genus c+k < g) : ∃ i : Fin k, oppositeVertex D c lab i ≠ c := by
  have hr := incident_edge_count_le D c lab hStar
  have hv : ∃ v : Fin D.components, v ≠ c := by
    by_contra hn
    have hall : ∀ v : Fin D.components, v=c := by
      intro v
      by_contra he
      exact hn ⟨v,he⟩
    have hsingle : (Finset.univ : Finset (Fin D.components))={c} := by
      ext v
      simp only [Finset.mem_univ,Finset.mem_singleton,true_iff]
      exact hall v
    have hcard := congrArg Finset.card hsingle
    simp only [Finset.card_univ,Fintype.card_fin,Finset.card_singleton] at hcard
    have hsum : (∑ v : Fin D.components, D.genus v)=D.genus c := by
      rw [hsingle,Finset.sum_singleton]
    omega
  obtain ⟨v,hv⟩ := hv
  obtain ⟨i,hi⟩ := outside_slot_exists D c lab hStar hConnected v hv
  exact ⟨i,fun h => hv (hi.symm.trans h)⟩

end WP.V5.Local.CutSlot
