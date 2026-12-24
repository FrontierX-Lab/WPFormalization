import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteForestFinalGeometry
import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteForestCuts.Cuts
import Papers.WP.Proof.RandomGeometry.V5BCNative.BlobComponent.InteriorComponent

/-! The marked original patch is exactly its uncut component after the
literal finite forest assembly. This is the component recovered by
cutting the actual strict tree. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Brownian.BC.FiniteForestCoding

open Common VertexRoot CyclicReroot FiniteAnySidePriorProposal FiniteAnySideBaseProposal
open FiniteUniformRootMark FiniteForestCuts
open WP.V5.Brownian.BC.Geometry

private theorem turnSide_surjective (r : Fin 3) : Function.Surjective (turnSide r) :=
  ((finRotate 3).symm.surjective.iterate r.val)

private theorem forestPaired_cross_isCut (d : FiniteForestSeed) (h : BlobPatchCell d.1 d.2.1.1)
    (hc : ∀ p : BlackPort d.1, StrictAdmissible (Real.pi / 2) (d.2.2 p).1 (d.2.2 p).2)
    (i : InteriorIndex d.1) (u : Σ p : BlackPort d.1, RealChildVertex (.inl (d.2.2 p)))
    (j k : Fin 3) (hp : forestPaired d (.inl i) j (.inr u) k) :
    forestCut d (.inl i) j (.inr u) k := by
  have hSupply := hp
  rcases hSupply with ⟨a,b,ha,hb,_⟩ | ⟨p,a,b,ha,hb,_⟩ |
    ⟨p,a,ha,hb,hk,hcPair⟩ | ⟨p,a,ha,hb,hj,_⟩
  · cases hb
  · cases ha
  · have hai := Sum.inl.inj ha
    have hbu := Sum.inr.inj hb
    subst a
    subst u
    subst k
    have hBlack : ¬ IsInterior d.1 (vertexPartitionEquiv d.1.shape (.inr p.val)) :=
      fun hi => p.property ((isInterior_leaf_iff d.1 p.val).mp hi)
    have hCut := (h.2.2 _ _ _ _ hcPair).2.1 ⟨⟨i,rfl⟩,hBlack⟩
    exact ⟨hp,(root_half d i j).mpr hCut.2.1,
      (child_half d p _ 0).mpr (strict_half_head_nonobtuse _ (hc p))⟩
  · cases ha

/-- The original physical patch and the marked component agree through
the given actual vertex diagram, with the original cut convention. -/
theorem finiteForestBase_component_readout (q : MarkedCode) (d : FiniteForestSeed)
    (h : BlobPatchCell d.1 d.2.1.1)
    (hc : ∀ p : BlackPort d.1, StrictAdmissible (Real.pi / 2) (d.2.2 p).1 (d.2.2 p).2)
    (E : Vertex (.inl (forgetMark q)) ≃ GraftVertex (finiteGraftedData d))
    (r : Vertex (.inl (forgetMark q)) → Fin 3) (s : ℝ) (hs : 0 < s)
    (hLeaf : ∀ v, IsLeaf (.inl (forgetMark q)) v ↔ forestLeaf d (E v))
    (hPair : ∀ v w j k, Paired (.inl (forgetMark q)) v j w k ↔
      forestPaired d (E v) (turnSide (r v) j) (E w) (turnSide (r w) k))
    (hL : ∀ v j, forestLambda d (E v) (turnSide (r v) j) =
      s * vertexLambdas (.inl (forgetMark q)) v j)
    (hMark : E (finiteMarkedVertex q) = .inl d.2.1.2.1) :
    ∀ v, (∃ i : InteriorIndex d.1, E v = .inl i) ↔
      blobProjection (.inl (forgetMark q)) v =
        blobProjection (.inl (forgetMark q)) (finiteMarkedVertex q) := by
  let T := forgetMark q
  let tc : Code := .inl T
  let P (v : Vertex tc) : Prop := ∃ i : InteriorIndex d.1, E v = .inl i
  have hPmarked : P (finiteMarkedVertex q) := ⟨_,hMark⟩
  have hCross (a b : Vertex tc) (j k : Fin 3) (hPaired : Paired tc a j b k)
      (ha : P a) (hb : ¬ P b) : CutPair tc a j b k := by
    obtain ⟨i,hi⟩ := ha
    cases hu : E b with
    | inl u => exact (hb ⟨u,hu⟩).elim
    | inr u =>
      have he := (hPair a b j k).mp hPaired
      rw [hi,hu] at he
      have hCut := forestPaired_cross_isCut d h hc i u _ _ he
      apply (diagram_cut q d E r s hs hLeaf hPair hL a b j k).mpr
      rw [hi,hu]
      exact hCut
  have hNoEscape (a b : Vertex tc) (hab : Relation.EqvGen (NoncutNeighbours tc) a b) :
      P a ↔ P b := by
    induction hab with
    | refl => rfl
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    | rel a b hN =>
      rcases hN with ⟨j,k,hP,hN⟩
      constructor
      · intro ha
        by_contra hb
        exact hN (hCross a b j k hP ha hb).2
      · intro hb
        by_contra ha
        have hC := hCross b a k j hP.symm hb ha
        exact hN ⟨hC.2.2,hC.2.1⟩
  let A : FiniteTree := ⟨d.1.shape,d.2.1.1⟩
  let H := vertexIndexEquiv A
  let f (v : Vertex (.inl A)) := E.symm (forestLiftPatchVertex d (H.symm v))
  have hF (i : InteriorIndex d.1) : f (H (interiorEmbedding d.1 i)) = E.symm (.inl i) := by
    change E.symm (forestLiftPatchVertex d (H.symm (H (interiorEmbedding d.1 i)))) = _
    rw [H.symm_apply_apply,forestLiftPatchVertex_interior]
  have hLiftEdge (a b : VertexIndex d.1.shape)
      (hN : NoncutNeighbours (.inl A) (H a) (H b))
      (ha : IsInterior d.1 a) (hb : IsInterior d.1 b) :
      NoncutNeighbours tc (f (H a)) (f (H b)) := by
    obtain ⟨i,rfl⟩ := ha
    obtain ⟨l,rfl⟩ := hb
    rcases hN with ⟨j,k,hp,hn⟩
    rw [hF,hF]
    let v := E.symm (.inl i)
    let w := E.symm (.inl l)
    obtain ⟨j',hj'⟩ := turnSide_surjective (r v) j
    obtain ⟨k',hk'⟩ := turnSide_surjective (r w) k
    have hp' : Paired tc v j' w k' := by
      apply (hPair v w j' k').mpr
      rw [hj',hk']
      change forestPaired d (E (E.symm (.inl i))) j (E (E.symm (.inl l))) k
      rw [E.apply_symm_apply,E.apply_symm_apply]
      exact Or.inl ⟨i,l,rfl,rfl,hp⟩
    refine ⟨j',k',hp',fun hCut => hn ?_⟩
    have hCut' := (diagram_cut q d E r s hs hLeaf hPair hL v w j' k').mp ⟨hp',hCut⟩
    rw [hj',hk'] at hCut'
    change forestCut d (E (E.symm (.inl i))) j (E (E.symm (.inl l))) k at hCut'
    rw [E.apply_symm_apply,E.apply_symm_apply] at hCut'
    exact ⟨(root_half d i j).mp hCut'.2.1,(root_half d l k).mp hCut'.2.2⟩
  have hLiftPath (a b : Vertex (.inl A))
      (hab : Relation.EqvGen (NoncutNeighbours (.inl A)) a b)
      (ha : IsInterior d.1 (H.symm a)) :
      Relation.EqvGen (NoncutNeighbours tc) (f a) (f b) := by
    induction hab with
    | refl => exact .refl _
    | rel a b hab =>
      obtain ⟨a,rfl⟩ := H.surjective a
      obtain ⟨b,rfl⟩ := H.surjective b
      rw [H.symm_apply_apply] at ha
      exact .rel _ _ (hLiftEdge a b hab ha ((patch_noncut_preserves_interior d.1 _ h.2.2 _ _ hab).mp ha))
    | symm a b hab ih =>
      have hStay := patch_eqvGen_preserves_interior d.1 _ h.2.2 a b hab
      exact .symm _ _ (ih (hStay.mpr ha))
    | trans a b c hab hbc ih₁ ih₂ =>
      have hStay := patch_eqvGen_preserves_interior d.1 _ h.2.2 a b hab
      exact .trans _ _ _ (ih₁ ha) (ih₂ (hStay.mp ha))
  intro v
  constructor
  · rintro ⟨i,hi⟩
    let m := d.2.1.2.1
    let a := H (interiorEmbedding d.1 i)
    let b := H (interiorEmbedding d.1 m)
    have hp : blobProjection (.inl A) a = blobProjection (.inl A) b :=
      patch_all_interior_same_blob d.1 _ h.2.2 _ ⟨m,rfl⟩ _ ⟨i,rfl⟩
    have hG := hLiftPath a b ((blobProjection_eq_iff _ _ _).mp hp)
      (by dsimp only [a]; rw [H.symm_apply_apply]; exact ⟨i,rfl⟩)
    change Relation.EqvGen (NoncutNeighbours tc)
      (f (H (interiorEmbedding d.1 i))) (f (H (interiorEmbedding d.1 m))) at hG
    rw [hF,hF,← hi,← hMark,E.symm_apply_apply,E.symm_apply_apply] at hG
    exact (blobProjection_eq_iff _ _ _).mpr hG
  · intro hv
    exact (hNoEscape v _ ((blobProjection_eq_iff _ _ _).mp hv)).mpr hPmarked

/-- In the original marked code, the exact physical vertices of the
selected marked component are the original interior vertices of the
forest patch. All cut seams are tested in the same original code. -/
theorem finiteForestBase_marked_component (q : MarkedCode) (d : FiniteForestSeed)
    (hrep : FiniteMarkedForestBaseRepresents q d)
    (hc : ∀ p : BlackPort d.1, StrictAdmissible (Real.pi / 2) (d.2.2 p).1 (d.2.2 p).2) :
    ∃ (e : Vertex (.inl (forgetMark q)) ≃ GraftVertex (finiteGraftedData d)),
      e (finiteMarkedVertex q) = .inl d.2.1.2.1 ∧
      ∀ v, (∃ i : InteriorIndex d.1, e v = .inl i) ↔
        blobProjection (.inl (forgetMark q)) v =
          blobProjection (.inl (forgetMark q)) (finiteMarkedVertex q) := by
  obtain ⟨h,_,E,r,s,hs,hLeaf,hPair,hL,hMark,_⟩ := hrep
  exact ⟨E,hMark,finiteForestBase_component_readout q d h hc E r s hs hLeaf hPair hL hMark⟩

end WP.V5.Brownian.BC.FiniteForestCoding
