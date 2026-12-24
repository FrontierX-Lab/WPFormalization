import Papers.WP.Proof.RandomGeometry.V5BCNative.PairedSideHeight.Paired
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualParentTree.Parents

/-! Every actual REAL child incoming side has a partner in the full graft.
Artificial incoming leaves are removed and replaced ONLY at address[]. -/
noncomputable section
namespace WP.V5.Brownian.BC.PairedSideHeight
open Common VertexRoot ActualParentTree FiniteAnySidePriorProposal DecorationPath
open WP.V5.Brownian.BC.Geometry CyclicReroot

lemma finite_real_incoming_partner (t : FiniteTree) (v : Vertex (.inl t)) (hv : v.val≠none) :
    ∃ (u : Vertex (.inl t)) (k : Fin 3),Paired (.inl t) v 0 u k := by
  obtain ⟨i,rfl⟩ := (vertexIndexEquiv t).surjective v
  cases i with
  | inl i => cases i;exact False.elim (hv rfl)
  | inr i =>
    exact ⟨vertexIndexEquiv t (parentIndex t.1 i),parentPort t.1 i,
      ((actual_Paired_indexed t _ _ _ _).mpr (Or.inl (parent_indexedDirected t.1 i))).symm⟩

lemma paired_to_none (c : Code) (v u : Vertex c) (j k : Fin 3)
    (hu : u.val=none) (hp : Paired c v j u k) : v.val=some [] := by
  rcases hp with hp | hp
  · obtain ⟨_,a,ha,_⟩ := hp
    rw [hu] at ha
    cases ha
  · obtain ⟨_,a,ha,hroot | hchild⟩ := hp
    · obtain ⟨rfl,_,_⟩ := hroot
      exact ha
    · obtain ⟨b,d,_,hb,_⟩ := hchild
      rw [hu] at hb
      cases hb

lemma actual_forest_incoming_partner (d : FiniteForestSeed) (p : BlackPort d.1)
    (v : RealChildVertex (.inl (d.2.2 p))) :
    ∃ (u : GraftVertex (finiteGraftedData d)) (k : Fin 3),
      forestPaired d (Sum.inr ⟨p,v⟩) 0 u k := by
  by_cases hfirst : v.val.val=some []
  · have hv : v=firstChildVertex (finiteGraftedData d) p := Subtype.ext (Subtype.ext hfirst)
    subst v
    let hp := mark_associatedCount_pos d.1 d.2.1.2
    let i := portInterior d.1 hp p
    exact ⟨Sum.inl i,portSide d.1 p,Or.inr (Or.inr (Or.inr ⟨p,i,rfl,rfl,rfl,
      portInterior_paired (finiteGraftedData d) hp p⟩))⟩
  · obtain ⟨u,k,hp⟩ := finite_real_incoming_partner (d.2.2 p) v.val v.property
    have hu : u.val≠none := fun he => hfirst (paired_to_none _ _ _ _ _ he hp)
    exact ⟨Sum.inr ⟨p,⟨u,hu⟩⟩,k,Or.inr (Or.inl ⟨p,v,⟨u,hu⟩,rfl,rfl,hp⟩)⟩

end WP.V5.Brownian.BC.PairedSideHeight
