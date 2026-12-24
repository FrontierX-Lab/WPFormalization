import Papers.WP.Proof.Local.GenuineCutModuli.ActualAdaptedPositiveParent
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalMeasuredAdaptedReferencePants
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalNativeInheritedFineChamberCut
import Papers.WP.Proof.Local.GenuineCutModuli.CutGluingUniqueness

/-! An internal cuff of the measured adapted parent lies in the very
coarse chamber named by its stock child slot. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set Function MeasureTheory
open scoped UpperHalfPlane MatrixGroups BigOperators

namespace WP.V5.GenuineChildCut

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource WP.V5.Local.Joint WP.V5.Local.Statements
open WP.V5.Local.MarkedReference
open WP.V5.Local.CutTree WP.V5.BoundaryRelabelProposal WP.V5.Spectral.ActualCuspCountProof
open WP.V5.Stage1.DisjointCarriers
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut
open WP.Geometry.HyperbolicCusps

private theorem gluing_cast_slot_parent {n r s k : ℕ} {F : MulticurveCutData n r}
    {D : MulticurveCutData n k} {j : Fin k ↪ Fin r}
    (G : F.Gluing j D) (h : r = s) (i : Fin r) (b : Fin 2) :
    (G.castFineRank h).vertexMap ((h ▸ F).edgeVertex (finCongr h i,b)) =
      G.vertexMap (F.edgeVertex (i,b)) := by
  subst s
  rfl

private theorem cast_fine_descriptor_components {n r s : ℕ} (F : MulticurveCutData n r)
    (h : r = s) : (h ▸ F).components = F.components := by subst s; rfl

private theorem gluing_cast_parent {n r s k : ℕ} {F : MulticurveCutData n r}
    {D : MulticurveCutData n k} {j : Fin k ↪ Fin r} (G : F.Gluing j D) (h : r = s)
    (v : Fin (h ▸ F).components) :
    (G.castFineRank h).vertexMap v =
      G.vertexMap (finCongr (cast_fine_descriptor_components F h) v) := by subst s; rfl

private theorem gluing_cast_flip {n r s k : ℕ} {F : MulticurveCutData n r}
    {D : MulticurveCutData n k} {j : Fin k ↪ Fin r} (G : F.Gluing j D) (h : r = s) (i : Fin k) :
    (G.castFineRank h).flip i = G.flip i := by subst s; rfl

universe u v w
variable {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u, v} Ψ}
  {H : HyperbolicCurveGeometry.{u, v, w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc}
  (W : ClassicalWPSource SB) (J : ClassicalBorderedSlices W)
  {g n r : ℕ} (hg : Stable g n)
  (D : MulticurveCutData n r) (st : ∀ c, Stable (D.genus c) (D.boundaryCount c))

local notation "S" => W.typeData g n hg
local notation "R" => (S).reference
local notation "P" => (S).referencePeripheral
local notation "p" => pantsDimension g n
local notation "kid" => fun c : Fin D.components => pantsDimension (D.genus c) (D.boundaryCount c)
local notation "T" => originalChildPantsDescriptor W D st
local notation "C" => D.refineByChildren (T)
local notation "m" => r + Fintype.card (D.ChildEdges (k := kid))
local notation "ι" => D.refineKeepEdges (k := kid)
local notation "split" => D.refinedEdgeIndex (k := kid)

set_option maxHeartbeats 1450000 in
-- The prescribed refinement is transported through the measured family of parent charts.
/-- The same measured adapted pants chart has all inherited fine cuffs
inside their exact original coarse child chambers, using the same numbered
coarsening of actual geodesics in the parent quotient. -/
theorem exists_positive_adapted_reference_with_inherited_cuffs
    (l : SL2Lift (Deck (R).val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (hD : D.ConnectedWithin Finset.univ)
    (hEuler : (∑ c, D.genus c) + r + 1 = g + D.components) :
    ∃ (E : ReferencePants (R) P g)
      (slot : Fin p ≃ Fin r ⊕ CutFNChildSlot D)
      (hRank : m = p) (e : Fin p ≃ Fin p)
      (I : (originalReferencePantsNativeDescriptor l E).Isomorphism
        ((hRank ▸ C).reindexFineCuffs e)),
      (∀ (L : Fin n → ℝ) (hL : ∀ i, 0 ≤ L i), ∃ M : MeasurablePhysicalFNCoordinates E L,
        M.measure = BorderedWP.markedFNMeasure ((J.typeSource g n hg).family.coordinates L hL)) ∧
      slot = e.trans ((finCongr hRank).symm.trans split) ∧
      let F := actualReferencePantsCut R l P E
      let j := ((ι).trans (finCongr hRank).toEmbedding).trans e.symm.toEmbedding
      let κ := F.classes ∘ j
      let hf := actual_reference_native_finite_area R l
      let β := peripheralCuspClassEquiv (R).val l P
      let hd := fun i k h => F.disjoint (j i) (j k) (j.injective.ne h)
      let E₀ := cutData l.group κ (F.injective.comp j.injective) (fun i => F.simple (j i)) hd hf β
      let η :=
        componentEquiv l.group κ (F.injective.comp j.injective) (fun i => F.simple (j i)) hd hf β
      let K := orderedCut l.group κ
      let B := nativeOrderedCutGluing l.group F.classes F.injective F.simple F.disjoint hf β j
      ∃ A : E₀.Isomorphism D,
        (∀ v, A.vertexEquiv (B.vertexMap v) = ((D.childVertexIndex (T)).symm
          (finCongr (cast_fine_descriptor_components (C) hRank) (I.vertexEquiv v))).1) ∧
        (∀ i : Fin r, A.flip i = I.flip (j i)) ∧
        ∀ (c : Fin D.components) (i : Fin ((kid) c)),
        Classes.trace l.group (F.classes (slot.symm (.inr ⟨c,i⟩))) ⊆
          ambientComponentImage l.group K
            (GlobalFactory.lift l.group K (η.symm (A.vertexEquiv.symm c))) := by
  obtain ⟨E,slot,hM,⟨hRank,e,hSlot,⟨I⟩⟩,_⟩ :=
    exists_adapted_marked_cut_product_on_all_faces W J hg D st l hD hEuler
  refine ⟨E,slot,hRank,e,I,?_,hSlot,?_⟩
  · intro L hL
    obtain ⟨M,hm,_⟩ := hM L hL
    exact ⟨M,hm⟩
  dsimp only
  let F := actualReferencePantsCut R l P E
  let j := ((ι).trans (finCongr hRank).toEmbedding).trans e.symm.toEmbedding
  let hf := actual_reference_native_finite_area R l
  let β := peripheralCuspClassEquiv (R).val l P
  have hj (i : Fin r) : j i = slot.symm (.inl i) := by
    apply slot.injective
    rw [Equiv.apply_symm_apply,hSlot]
    change (split) ((finCongr hRank).symm (e (e.symm ((finCongr hRank) ((ι) i))))) = _
    rw [e.apply_symm_apply,Equiv.symm_apply_apply,D.refinedEdgeIndex_keep]
  have hT (c : Fin D.components) := original_child_pants_descriptor_properties W D st c
  have hChildEuler (c : Fin D.components) :
      (∑ v : Fin ((T) c).components, ((T) c).genus v) + (kid) c + 1 =
        D.genus c + ((T) c).components := by
    simp only [fun v => ((hT c).2.1 v).1,Finset.sum_const_zero,zero_add]
    exact (hT c).2.2
  let K := D.refineByChildren_gluing (T) (fun c => (hT c).1) hChildEuler
  let K' := (K.castFineRank hRank).reindexFineCuffs e
  let B := nativeOrderedCutGluing l.group F.classes F.injective F.simple F.disjoint hf β j
  obtain ⟨A,hA,hFlip⟩ := B.coarse_isomorphism_preserves_parent_map (K'.relabelFine I)
  have hParent (v : Fin (originalReferencePantsNativeDescriptor l E).components) :
      A.vertexEquiv (B.vertexMap v) = ((D.childVertexIndex (T)).symm
        (finCongr (cast_fine_descriptor_components (C) hRank) (I.vertexEquiv v))).1 := by
    have h := hA v
    change A.vertexEquiv (B.vertexMap v) = (K.castFineRank hRank).vertexMap (I.vertexEquiv v) at h
    rw [gluing_cast_parent] at h
    exact h
  have hOrientation (i : Fin r) : A.flip i = I.flip (j i) := by
    have h := hFlip i
    change A.flip i = (false ^^ (I.flip (j i) ^^ (K.castFineRank hRank).flip i)) at h
    rw [gluing_cast_flip] at h
    change A.flip i = (false ^^ (I.flip (j i) ^^ false)) at h
    simpa using h
  refine ⟨A,hParent,hOrientation,fun c i => ?_⟩
  let u := slot.symm (.inr ⟨c,i⟩)
  have hu : u ∉ range j := by
    rintro ⟨d,hd⟩
    have ht := congrArg slot hd
    change slot (j d) = slot (slot.symm (.inr ⟨c,i⟩)) at ht
    rw [hj,Equiv.apply_symm_apply,Equiv.apply_symm_apply] at ht
    cases ht
  have hIndex : e u = (finCongr hRank) (D.refineInsideEdge (k := kid) ⟨c,i⟩) := by
    apply (finCongr hRank).symm.injective
    apply (split).injective
    have hA := congrArg (fun f : Fin p ≃ Fin r ⊕ CutFNChildSlot D => f u) hSlot.symm
    have hEq := hA.trans (slot.apply_symm_apply (Sum.inr ⟨c,i⟩))
    change (split) ((finCongr hRank).symm (e u)) = Sum.inr ⟨c,i⟩ at hEq
    rw [hEq,Equiv.symm_apply_apply,D.refinedEdgeIndex_inside]
  have hLabel (b : Fin 2) :
      K'.vertexMap (((hRank ▸ C).reindexFineCuffs e).edgeVertex (u,b)) = c := by
    change (K.castFineRank hRank).vertexMap ((hRank ▸ C).edgeVertex (e u,b)) = c
    rw [hIndex,gluing_cast_slot_parent,D.refineByChildren_inside_edge]
    change ((D.childVertexIndex (T)).symm ((D.childVertexIndex (T)) _)).1 = c
    rw [Equiv.symm_apply_apply]
  have hFine := hA ((originalReferencePantsNativeDescriptor l E).edgeVertex (u,0))
  change A.vertexEquiv (B.vertexMap
      ((originalReferencePantsNativeDescriptor l E).edgeVertex (u,0))) =
    K'.vertexMap (I.vertexEquiv
      ((originalReferencePantsNativeDescriptor l E).edgeVertex (u,0))) at hFine
  rw [I.edge_eq,hLabel] at hFine
  have hVertex := (A.vertexEquiv.eq_symm_apply).mpr hFine
  have hTrace := original_removed_fine_trace_subset_labelled_coarse_chamber l.group F.classes
    F.injective F.simple F.disjoint hf β j u hu 0
  let K₀ := orderedCut l.group (F.classes ∘ j)
  let E₀ := componentEquiv l.group (F.classes ∘ j) (F.injective.comp j.injective)
    (fun i => F.simple (j i)) (fun i k h => F.disjoint (j i) (j k) (j.injective.ne h)) hf β
  change Classes.trace l.group (F.classes u) ⊆ ambientComponentImage l.group K₀
    (GlobalFactory.lift l.group K₀ (E₀.symm (B.vertexMap
      ((originalReferencePantsNativeDescriptor l E).edgeVertex (u,0))))) at hTrace
  rw [hVertex] at hTrace
  exact hTrace

end WP.V5.GenuineChildCut
