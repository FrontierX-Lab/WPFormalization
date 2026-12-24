import Papers.WP.Proof.RandomGeometry.V5BCNative.P0AuthorRebase.GraftBoundary

/-! All and only the retained vertices belong to the actual root component. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.Brownian.BC.P0AuthorRebase

open Common VertexRoot SourceTail P0RootProposal OrdinaryOffspring
open WP.V5.Brownian.BC.Geometry
open MeasureTheory Set Function

open CyclicReroot RootForestAddresses RootForestEdges

def inPatch (w : Spine 0) (d : RootInfiniteSeed) (v : Vertex (.inr w)) : Prop :=
  ∃ i : InteriorIndex d.1, v.val = (patchInterior d i).val

theorem covered (w : Spine 0) (d : RootInfiniteSeed) (hr : RootPortRed d.1)
    (v : Vertex (.inr w)) :
    inPatch w d v ∨
      ∃ (j : BlackPort d.1) (p : List Bool), v.val = some (rootPortPath d j ++ p) := by
  rcases d with ⟨⟨s,red⟩,x,i,f,z⟩
  change red = some (.inl ()) at hr
  subst red
  let D : RootInfiniteSeed := ⟨incomingRedPatch s,x,i,f,z⟩
  obtain ⟨v',hv'⟩ := (actualRootAddressEquiv s).surjective v.val
  rcases v' with a | ⟨j,p⟩
  · exact Or.inl ⟨a,hv'.symm.trans (actual_interior_address s x a)⟩
  · have hj : rootPortPath D j = blackPortAddress s j := by
      unfold rootPortPath
      change (vertexIndexEquiv ⟨s,x⟩ (vertexPartitionEquiv s (.inr j.val))).val.getD [] = _
      rw [←actual_black_port_address s x j]
      rfl
    refine Or.inr ⟨j,p,?_⟩
    change v.val = some (rootPortPath D j ++ p)
    rw [hj]
    exact hv'.symm

theorem patch_closed (w : Spine 0) (d : RootInfiniteSeed) (hr : RootPortRed d.1)
    (hb : RootBoundary w d) {u v : Vertex (.inr w)}
    (h : NoncutNeighbours (.inr w) u v) (hu : inPatch w d u) : inPatch w d v := by
  rcases covered w d hr v with h' | ⟨j,p,hv⟩
  · exact h'
  obtain ⟨i,hi⟩ := hu
  obtain ⟨a,b,hp,hn⟩ := h
  have hn' (q : List Bool) : u.val ≠ some (rootPortPath d j ++ q) := by
    rw [hi]
    exact actual_patch_not_below_port d hr i j q
  obtain ⟨rfl,_⟩ := paired_outside_cone _ _ _ _ _ hv hn' a b hp
  rw [List.append_nil] at hv
  obtain ⟨v',hv',_,hc⟩ := hb j
  have he : (patchStub d j).val = some (rootPortPath d j) := by
    rcases d with ⟨⟨s,red⟩,x,I,f,z⟩
    change red = some (.inl ()) at hr
    subst red
    unfold rootPortPath
    change (vertexIndexEquiv ⟨s,x⟩ (vertexPartitionEquiv s (.inr j.val))).val =
      some ((vertexIndexEquiv ⟨s,x⟩ (vertexPartitionEquiv s (.inr j.val))).val.getD [])
    rw [←actual_black_port_address s x j]
    rfl
  have h2 := (paired_address_congr _ _ _ _ _ _ hi (hv.trans he.symm) a b).mp hp
  obtain ⟨u',hu',hc'⟩ := hc i a b h2
  have hu'eq : u' = u := Subtype.ext (hu'.trans hi.symm)
  have hv'eq : v' = v := Subtype.ext (hv'.trans (he.trans hv.symm))
  subst u'
  subst v'
  exact (hn hc'.2).elim

theorem patch_invariant (w : Spine 0) (d : RootInfiniteSeed) (hr : RootPortRed d.1)
    (hb : RootBoundary w d) {u v : Vertex (.inr w)}
    (h : Relation.EqvGen (NoncutNeighbours (.inr w)) u v) :
    inPatch w d u ↔ inPatch w d v := by
  induction h with
  | rel a b hab =>
    refine ⟨patch_closed w d hr hb hab,patch_closed w d hr hb ?_⟩
    obtain ⟨j,k,hp,hn⟩ := hab
    exact ⟨k,j,hp.symm,fun h => hn h.symm⟩
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ h₁ h₂ => exact h₁.trans h₂

theorem patch_adjacent (w : Spine 0) (d : RootInfiniteSeed) (hx : BlobPatchCell d.1 d.2.1)
    (hc : RootCoordinates w d) (i j : InteriorIndex d.1) (a b : Fin 3)
    (hp : Paired (patchCode d) (patchInterior d i) a (patchInterior d j) b)
    {u v : Vertex (.inr w)} (hu : u.val = (patchInterior d i).val)
    (hv : v.val = (patchInterior d j).val) : blobProjection (.inr w) u = blobProjection _ v := by
  obtain ⟨u',hu',ha,_⟩ := hc i
  obtain ⟨v',hv',hb,_⟩ := hc j
  have he : u' = u := Subtype.ext (hu'.trans hu.symm)
  have he' : v' = v := Subtype.ext (hv'.trans hv.symm)
  subst u'
  subst v'
  have hf := (hx.2.2 (interiorEmbedding d.1 i) (interiorEmbedding d.1 j) a b hp).1
    ⟨⟨i,rfl⟩,⟨j,rfl⟩⟩
  apply (blobProjection_eq_iff _ _ _).mpr
  exact Relation.EqvGen.rel _ _ ⟨a,b,(paired_address_congr _ _ u v _ _ hu hv a b).mpr hp,
    fun h => hf ⟨hp,(half_congr ha a).mp h.1,(half_congr hb b).mp h.2⟩⟩

end WP.V5.Brownian.BC.P0AuthorRebase
