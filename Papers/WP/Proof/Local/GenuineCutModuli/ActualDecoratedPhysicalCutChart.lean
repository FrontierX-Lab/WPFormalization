import Papers.WP.Proof.Local.GenuineCutModuli.ActualClassicalMeasuredMarking
import Papers.WP.Proof.Local.GenuineCutModuli.ActualDecoratedAdaptedFibre
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalInheritedChildMarking
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalAdaptedParentCoordinates
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalReferenceMarkedChildReadoutReindex
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalAdaptedCutAxisCompatibility
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalMeasuredChildPointRepresentative
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalAdaptedPhysicalInternalWaist
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalNativeChamberSpectatorReadout
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalInternalCuffMatchedMarking
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalInternalCuffCoordinateReadout
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalMeasuredChildFibreReadout
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalMeasuredChildCoordinateUpdate
import Papers.WP.Proof.Local.GenuineCutModuli.ActualMeasuredChildChart
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalAdaptedRelativeChildKernel
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalAdaptedAmbientKernelPeriods

import Papers.WP.Proof.Local.GenuineCutModuli.OriginalNativeMeasuredWindow
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalDisintegrationMeasuredAssembly
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalAdaptedMeasuredFibreIntegration
import Papers.WP.Proof.Local.GenuineCutModuli.ActualParentOrbifoldCover

/-! The original physical FN and full measured chart on the same adapted axes. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false

open Set Function MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal BigOperators

namespace WP.V5.GenuineChildCut

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.Statements WP.V5.Local.CosetUnfolding WP.V5.Local.CutNielsen WP.V5.Local.CutTree
open WP.V5.Local.BorderedSource
open WP.V5.Local.MarkedReference WP.V5.Stage1.CoherentLift WP.V5.Stage1.DisjointCarriers
open WP.V5.Stage1.TrueCutRecording WP.V5.Spectral.ActualCuspCountProof
open WP.V5.BoundaryRelabelProposal WP.V5.Local.CoreMarking WP.V5.ActualCutFibre WP.V5.ReindexedCut
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut
open WP.Geometry.HyperbolicCusps

universe u v w

set_option maxHeartbeats 3500000 in
-- The full dependent product carries each labelled component and its marked action.
set_option maxRecDepth 6500 in
-- The full dependent product carries each labelled component and its marked action.
/-- Extract the actual measured chart before integrating out the twists.
The original adapted construction is used with the decorated fibre formula. -/
theorem exists_decorated_physical_cut_chart
    {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u, v} Ψ}
    {H : HyperbolicCurveGeometry.{u, v, w} G} (Ambient : AmbientRealization H)
    (hc : CompleteAmbient Ambient) {SB : SourceBundle Ambient hc}
    (W₀ : ClassicalWPSource SB) (Slices : ClassicalBorderedSlices W₀)
    {g n r : ℕ} (D : MulticurveCutData n r) (st : ∀ c, Stable (D.genus c) (D.boundaryCount c))
    (hg : Stable g n) (i₀ : Fin r)
    (β : ∀ parent : G.Moduli g n (fun _ => 0), Fin n ≃
      ParabolicCuspClass (chosenSourceLift (Ambient.model g n parent).surface).group)
    (hLabels : SourceLabelsAgree Ambient hc β W₀ hg)
    (hConn : D.ConnectedWithin Finset.univ)
    (hEuler : (∑ c, D.genus c) + r + 1 = g + D.components) :
    let S := W₀.typeData g n hg
    let P := S.referencePeripheral
    let R := S.reference
    let l := classicalLift (Deck R.val) R.val.property.2
    let _ : DiscreteTopology l.group := classicalLift_discrete (Deck R.val) R.val.property.2
    let _ : IsCancelSMul l.group ℍ := classicalLift_free (Deck R.val) R.val.property.2
    let ν := Measure.pi fun c => positiveCoordinateMeasure (D.genus c) (D.boundaryCount c)
    ∃ (E : ReferencePants R P g) (B₀ : FN.ClassicalFNCoordinates E)
      (kept : Fin r ↪ Fin (pantsDimension g n))
      (chart : MarkedClass P ≃ᵐ PositiveLengths r × ((Fin r → ℝ) × CutFNPositiveChildren D)),
      let a := fun i => E.axis (kept i)
      let coord := B₀.chart
      let T := referenceOrderedOrientedStabilizer S.markingGroup a
      ∃ (ha : IsSimpleCut R.val a),
      Nonempty ((cutData l.group (prescribedNativeTuple R.val l a)
        (prescribedNativeTuple_simple_disjoint R.val l a ha).1
        (prescribedNativeTuple_simple_disjoint R.val l a ha).2.1
        (prescribedNativeTuple_simple_disjoint R.val l a ha).2.2
        (actual_reference_native_finite_area R l) (peripheralCuspClassEquiv R.val l
          P)).Isomorphism D) ∧
      MeasurePreserving chart (markedFNMeasure S.fn) (positiveLengthMeasure.prod (volume.prod ν)) ∧
      (∀ p i, (chart p).1.val i = (coord p).val.1 (kept i)) ∧
      (∀ p i, (chart p).2.1 i = (coord p).val.2 (kept i)) ∧
      (∀ p, (fun i => originalCompleteMarkedLength (a i).deck p) = (chart p).1.val) ∧
      OriginalMarkedWindowChildMap Ambient hc W₀ Slices hg β D st a (fun p =>
        markedCutOfJointCoordinates W₀ Slices D st (chart p).1 (chart p).2.2) ∧
      ∀ (f : MarkedClass P → ℝ≥0∞), Measurable f →
        (∀ (k : T) p, f (WPSource.move P S.markingAction k.val.val p) = f p) →
        ∀ w : MarkedClass P → ℝ≥0∞, Measurable w →
        (∀ p : MarkedClass P, (∑' k : T, w (WPSource.move P S.markingAction k.val.val p)) = 1) →
        ∀ x : PositiveLengths r,
        (∫⁻ z : (Fin r → ℝ) × CutFNPositiveChildren D,
          f (chart.symm (x,z)) * w (chart.symm (x,z)) ∂volume.prod ν) =
          ∫⁻ t in physicalTwistBox x, ∫⁻ y : PieceTuple (G := G) D x.val,
            f (chart.symm (x,t,jointTwistCoordinates W₀ Slices D st x y))
              ∂pieceWP (G := G) D x.val := by
  dsimp only
  classical
  let S := W₀.typeData g n hg
  let R := S.reference
  let P := S.referencePeripheral
  let Z := (Slices.typeSource g n hg).family.zero
  let l := classicalLift (Deck R.val) R.val.property.2
  let _ : DiscreteTopology l.group := classicalLift_discrete (Deck R.val) R.val.property.2
  let _ : IsCancelSMul l.group ℍ := classicalLift_free (Deck R.val) R.val.property.2
  let stock := originalChildPantsDescriptor W₀ D st
  let fineShape := D.refineByChildren stock
  let edgeRank (c : Fin D.components) := pantsDimension (D.genus c) (D.boundaryCount c)
  obtain ⟨E,C₀,slot,hRank,e,I,hMeasure₀,hSlot,hNative⟩ :=
    exists_original_measured_adapted_reference_pants_with_inherited_cuffs W₀ Slices hg D
      st l hConn hEuler
  obtain ⟨B₀,C,hC,hTop⟩ := exists_classical_same_marked_measure C₀ Z
  have hMeasure : C.measure.map Z.marked = markedFNMeasure S.fn := by rw [hC]; exact hMeasure₀
  let F₀ := actualReferencePantsCut R l P E
  let kept := ((D.refineKeepEdges (k := edgeRank)).trans (finCongr
    hRank).toEmbedding).trans e.symm.toEmbedding
  let κ := F₀.classes ∘ kept
  let hInj := F₀.injective.comp kept.injective
  let hSimple := fun i : Fin r => F₀.simple (kept i)
  let hDisjoint := fun (i j : Fin r) h => F₀.disjoint (kept i) (kept j) (kept.injective.ne h)
  let hFinite := actual_reference_native_finite_area R l
  let labels₀ := peripheralCuspClassEquiv R.val l P
  let Q := cutData l.group κ hInj hSimple hDisjoint hFinite labels₀
  let Dglue := nativeOrderedCutGluing l.group F₀.classes F₀.injective F₀.simple
    F₀.disjoint hFinite labels₀ kept
  obtain ⟨A₀,hParent,hFlip,hTrace⟩ := hNative
  have hKeep (i : Fin r) : slot (kept i) = Sum.inl i := by
    rw [hSlot]
    change D.refinedEdgeIndex (k := edgeRank) ((finCongr hRank).symm
      (e (e.symm ((finCongr hRank) ((D.refineKeepEdges (k := edgeRank)) i))))) = _
    rw [Equiv.apply_symm_apply,Equiv.symm_apply_apply]
    exact D.refinedEdgeIndex_keep i
  have cast_components {j k : ℕ} (D₁ : MulticurveCutData n j) (h : j = k) :
      (h ▸ D₁).components = D₁.components := by
    subst k
    rfl
  have hParent' (v : Fin (originalReferencePantsNativeDescriptor l E).components) :
      A₀.vertexEquiv (Dglue.vertexMap v) =
        (D.adaptedChildVertexEquiv stock (originalReferencePantsNativeDescriptor l E)
          hRank e I v).1 := by
    unfold MulticurveCutData.adaptedChildVertexEquiv
    rw [original_refined_vertex_rank_cast W₀ D st hRank (cast_components fineShape hRank)]
    exact hParent v
  have hInitial (c : Fin Q.components) :=
    exists_original_reference_chamber_coordinates_reindex Slices R l κ hInj hSimple
      hDisjoint hFinite P c
      (st (A₀.vertexEquiv c)) (A₀.genus_eq c).symm (A₀.boundaryIndexEquiv c)
  choose old oldLabel oldCore oldMeas oldLen using hInitial
  have hAdapted (c : Fin Q.components) :=
    exists_original_inherited_child_marking W₀ R l P F₀.classes F₀.injective F₀.simple F₀.disjoint
      hFinite kept D st A₀ hRank e I slot hSlot hKeep hParent' hFlip hTrace c (old c)
  choose M b d hFine hInside hAmbientWord hLocalWord using hAdapted
  have hTarget (t : Fin D.components) :=
    exists_original_child_marking_target_reindex W₀ R l P F₀.classes F₀.injective
      F₀.simple F₀.disjoint
      hFinite kept D st A₀ t (M (A₀.vertexEquiv.symm t))
  choose N hSameDeck using hTarget
  obtain ⟨U,hU,hULength,hURefs⟩ :=
    exists_original_reference_marked_child_readout_reindex_of_markings
    Slices R l κ hInj hSimple hDisjoint hFinite P D A₀ st Z N
  let coord := originalAdaptedParentCoordinates E C Z
  have hCoord : MeasurePreserving coord (markedFNMeasure S.fn) (positiveCoordinateMeasure g n) :=
    originalAdaptedParentCoordinates_measurePreserving E C Z _ hMeasure
  have hReadLength (p : PositiveFNDomain g n) (i : Fin r) :
      (U (coord.symm p)).1.val i = p.val.1 (slot.symm (.inl i)) := by
    have hClass := original_adapted_physical_word_eq_native R P l E (kept i)
    rw [hULength]
    change markedReferencePhysicalLength Z (nativeReferencePSLAxis R.val l (κ i)).deck
      (coord.symm p) = _
    calc
      _ = (coord (coord.symm p)).val.1 (kept i) :=
        original_adapted_parent_coordinates_reference_length E C Z (kept i) _ hClass (coord.symm p)
      _ = _ := by rw [coord.apply_symm_apply,←hKeep i,slot.symm_apply_apply]
  let V (t : Fin D.components) := A₀.vertexEquiv.symm t
  let order (t : Fin D.components) := (originalPieceCuspWallOrder Q (V t)).trans
    ((A₀.symm.boundaryIndexEquiv t).symm)
  let walls := orderedCut l.group κ
  let z (c : Fin Q.components) := FiniteCut.GlobalFactory.lift l.group walls
    ((componentEquiv l.group κ hInj hSimple hDisjoint hFinite labels₀).symm c)
  let Γ (c : Fin Q.components) := cutSurface R.val l walls (z c)
  let mixed (c : Fin Q.components) :=
    orderedNativeMixedLift R l κ hInj hSimple hDisjoint hFinite labels₀ c
  let sub (c : Fin Q.components) :=
    original_finite_cut_deck_inclusion R l walls (z c) (Γ c) (mixed c) rfl
  let J (t : Fin D.components) := markedChamberDeckEmbedding (N t) (sub (V t))
  choose hLabel hCore hJoint using hURefs
  have hRep (t : Fin D.components) (ρ : BorderedWP.MarkedRepresentation P (fun _ => 0)) :
      let p := U (Z.marked (BorderedWP.toMarkedClass ρ))
      ∃ v : PieceRepresentation W₀ D st p.1.val t,
        v.val = restrictMarkedHolonomy (J t) ρ.val ∧ BorderedWP.toMarkedClass v = p.2 t := by
    intro p
    let τ : TotalRepresentation P univ := ⟨(zeroFace n,ρ.val),ρ.property⟩
    have hz : (markedSlice P (zeroFace n) ∘ Z.marked.symm)
        (Z.marked (BorderedWP.toMarkedClass ρ)) = Quot.mk _ τ := by
      change markedSlice P (zeroFace n) (Z.marked.symm (Z.marked (BorderedWP.toMarkedClass ρ))) = _
      rw [Z.marked.symm_apply_apply]
      rfl
    have h := hJoint t (Z.marked (BorderedWP.toMarkedClass ρ))
    dsimp only at h
    rw [hz] at h
    apply original_measured_child_point_rep_of_reference_coordinates Slices D st t (order t) (N t)
      (sub (V t)) (hCore t) P _ (hLabel t) ρ p
    · rw [show p.1 = markedReferenceLengths Z l (nativeReferencePSLAxis R.val l ∘ κ)
          (Z.marked (BorderedWP.toMarkedClass ρ)) from hULength _]
      exact h.1
    · exact h.2
  let axes := nativeReferencePSLAxis R.val l ∘ κ
  let chamber (c : Fin Q.components) :=
    originalNativeRegluingChamber R l P κ hInj hSimple hDisjoint hFinite c
  let child (c : Fin Q.components) := componentSurface R.val axes (chamber c)
  let region (c : Fin Q.components) := CutTree.componentRegion R.val axes (chamber c)
  let inc (c : Fin Q.components) :=
    Subgroup.inclusion (subgroupPSL_le R.val (CutTree.componentStabilizer R.val axes (chamber c)))
  let hSurface (c : Fin Q.components) := original_native_regluing_chamber_surface R l P κ
    hInj hSimple hDisjoint hFinite c
  let nativeN (t : Fin D.components) := (N t).equalSurface (hSurface (V t))
  let nativeM (c : Fin Q.components) := (M c).equalSurface (hSurface c)
  let stockSurface (t : Fin D.components) :=
    (W₀.typeData (D.genus t) (D.boundaryCount t) (st t)).reference.val
  let stockAxis (t : Fin D.components) (i : Fin (edgeRank t)) :=
    (W₀.typeData (D.genus t) (D.boundaryCount t) (st t)).pants.axis i
  have hCompare (t : Fin D.components) :
      J t = (inc (V t)).comp (nativeN t).equivalence.toMonoidHom := by
    ext d
    change ((N t).equivalence d : PSL2) = ((nativeN t).equivalence d : PSL2)
    simp only [nativeN,
        CoreMarking.equalSurface_equivalence,MulEquiv.trans_apply,equalSurfaceDeck_coe]
  have hAxisCast (u t : Fin D.components) (ht : u = t) (i : Fin (edgeRank t)) :
      equalSurfaceDeck (congrArg stockSurface ht.symm) (stockAxis t i).deck =
        (stockAxis u ((finCongr (congrArg edgeRank ht)).symm i)).deck := by
    subst t
    rfl
  have hLocalTarget (t : Fin D.components) (i : Fin (edgeRank t)) :
      let h := A₀.vertexEquiv.apply_symm_apply t
      let j := (finCongr (congrArg edgeRank h)).symm i
      pslConjugateOrInverse ((nativeN t).equivalence (stockAxis t i).deck) (b (V t) j).deck := by
    intro h j
    have hEq : (nativeN t).equivalence (stockAxis t i).deck =
        (nativeM (V t)).equivalence (stockAxis (A₀.vertexEquiv (V t)) j).deck := by
      apply Subtype.ext
      simp only [nativeN,
        nativeM,CoreMarking.equalSurface_equivalence,MulEquiv.trans_apply,equalSurfaceDeck_coe]
      rw [hSameDeck t,hAxisCast _ _ h]
    rw [hEq]
    exact hLocalWord (V t) j
  let keepIndex (i : Fin r) := slot.symm (Sum.inl i)
  let ownIndex (t : Fin D.components) (i : Fin (edgeRank t)) := slot.symm (Sum.inr ⟨t,i⟩)
  let stockPants (t : Fin D.components) :=
    (W₀.typeData (D.genus t) (D.boundaryCount t) (st t)).pants
  let read (p : PositiveFNDomain g n) :=
    actualMarkedChildCoordinates W₀ Slices D st (U (coord.symm p))
  have hOwnCast (u t : Fin D.components) (h : u = t) (i : Fin (edgeRank t)) :
      ownIndex u ((finCongr (congrArg edgeRank h)).symm i) = ownIndex t i := by
    subst t
    rfl
  have hNativeAxis (t : Fin D.components) (i : Fin (edgeRank t)) :
      let h := A₀.vertexEquiv.apply_symm_apply t
      let j := (finCongr (congrArg edgeRank h)).symm i
      pslConjugateOrInverse (E.axis (ownIndex t i)).deck ((inc (V t)) (b (V t) j).deck) := by
    intro h j
    apply original_adapted_inherited_ambient_word R P l E kept (V t) (ownIndex t i) (b
      (V t) j) (d (V t) j)
    have hWord := hAmbientWord (V t) j
    change (b (V t) j).deck.val =
      (l.equivalence (d (V t) j *
        (deckEquiv l.group).symm
          (Classes.representative l.group (F₀.classes (ownIndex (A₀.vertexEquiv (V t)) j))).deck *
        (d (V t) j)⁻¹) : PSL2) at hWord
    rwa [hOwnCast _ _ h] at hWord
  have hOwn (t : Fin D.components) (i : Fin (edgeRank t)) :
      ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
        ∀ (p : PositiveFNDomain g n) (s : ℝ),
          read (borderedFNTwistCoordinate (ownIndex t i) p s) t =
            borderedFNTwistCoordinate i (read p t) (ε*s) := by
    let c := V t
    let j := (finCongr (congrArg edgeRank (A₀.vertexEquiv.apply_symm_apply t))).symm i
    let u := ownIndex t i
    have hOutside : u ∉ range kept := by
      rintro ⟨k,hk⟩
      have contradiction : Sum.inl k = Sum.inr (⟨t,i⟩ : CutFNChildSlot D) := by
        rw [←hKeep k,hk]
        exact slot.apply_symm_apply _
      cases contradiction
    have hMatch := exists_original_internal_cuff_matched_marking R.val axes (chamber c)
      (W₀.typeData (D.genus t) (D.boundaryCount t) (st t)).reference (stockAxis t i)
        ((stockPants t).sides i)
      (E.axis u) (E.sides u) (nativeN t).equivalence (nativeN t).plane (nativeN t).oriented
      (nativeN t).equivariant (b c j) (hInside c j) (hLocalTarget t i) (hNativeAxis t i)
      ((stockPants t).simple i) (original_adapted_physical_internal_simple R P l E kept u hOutside)
    obtain ⟨ε,hε,hUpdate⟩ := original_inherited_physical_cuff_coordinate_covariance E (stockPants t)
      u i (J t) (by rw [hCompare t]; exact hMatch)
    refine ⟨ε,hε,?_⟩
    exact original_measured_child_coordinates_update W₀ Slices D st t E C Z keepIndex U
      (J t) hReadLength (hRep t) u (fun s q => borderedFNTwistCoordinate i q (ε*s))
      (fun x ρ τ a b ha hb s ht => hUpdate ((Slices.typeSource _ _ (st t)).family.coordinates _
        (cutLengthFace D x t).nonnegative) ρ τ a b ha hb s ht)
  have hInternal (p : PositiveFNDomain g n) (t : Fin D.components) (i : Fin (edgeRank t)) :
      (read p t).val.1 i = p.val.1 (ownIndex t i) := by
    let c := V t
    let j := (finCongr (congrArg edgeRank (A₀.vertexEquiv.apply_symm_apply t))).symm i
    have hIncl := pslConjugate_inclusion (Gamma := child c) (Delta := R.val)
      (subgroupPSL_le R.val (CutTree.componentStabilizer R.val axes (chamber c)))
      (hLocalTarget t i)
    have hWord : pslConjugateOrInverse (E.axis (ownIndex t i)).deck ((J t) (stockAxis t
      i).deck) := by
      rw [hCompare t]
      exact pslConjugateOrInverse_equivalence.trans (hNativeAxis t i)
        (pslConjugateOrInverse_equivalence.symm hIncl)
    exact original_measured_child_coordinates_internal_length W₀ Slices D st t E C Z U
      (J t) (hRep t)
      (ownIndex t i) i hWord p
  have hSpectator (t : Fin D.components) (i : Fin (pantsDimension g n))
      (hSpec : i ∈ range kept ∨ ∃ c : Fin Q.components, V t ≠ c ∧
        Classes.trace l.group (F₀.classes i) ⊆ ambientComponentImage l.group walls (z c))
      (p : PositiveFNDomain g n) (s : ℝ) :
      read (borderedFNTwistCoordinate i p s) t = read p t := by
    apply original_measured_child_coordinates_update W₀ Slices D st t E C Z keepIndex U
      (J t) hReadLength (hRep t) i (fun _ v => v) _ p s
    intro x ρ τ u v hu hv d ht
    rw [hCompare t] at hu hv
    have hEq := original_native_chamber_spectator_preserves_marked_readout R P l E kept (V t) i
      hSpec (nativeN t).equivalence ρ τ u v hu hv d ht
    exact congrArg (((Slices.typeSource _ _ (st t)).family.coordinates _
      (cutLengthFace D x t).nonnegative).chart) hEq.symm
  have hKeepTwist (p : PositiveFNDomain g n) (i : Fin r) (s : ℝ) :
      read (borderedFNTwistCoordinate (keepIndex i) p s) = read p := by
    funext t
    exact hSpectator t _ (Or.inl ⟨i,slot.eq_symm_apply.mpr (hKeep i)⟩) p s
  have hOther (p : PositiveFNDomain g n) (t : Fin D.components) (i : Fin (edgeRank t))
      (s : ℝ) (u : Fin D.components) (h : u ≠ t) :
      read (borderedFNTwistCoordinate (ownIndex t i) p s) u = read p u := by
    exact hSpectator u _ (Or.inr ⟨V t,A₀.vertexEquiv.symm.injective.ne h,hTrace t i⟩) p s
  choose ε hSign hOwnTwist using hOwn
  let sign (i : CutFNChildSlot D) := ε i.1 i.2
  obtain ⟨chart,hChart,hChartLen,hChartTwist,hChartChild,hChartRead⟩ :=
    exists_actual_measured_child_chart W₀ Slices D st (markedFNMeasure S.fn) coord hCoord slot U hU
      hReadLength hInternal sign (fun i => hSign i.1 i.2) hKeepTwist (fun p c i s =>
        hOwnTwist c i p s) hOther
  let Aut := S.markingGroup
  let B := (Slices.typeSource g n hg).family.action (fun _ => 0) (fun _ => le_rfl)
  let physical (i : Fin r) := E.axis (kept i)
  let T := referenceOrderedOrientedStabilizer Aut physical
  have hPhysical : IsSimpleCut R.val physical :=
    ⟨fun i => E.simple (kept i),fun i j h => E.disjoint (kept i) (kept j) (kept.injective.ne h)⟩
  obtain ⟨φNative,hφNative,hNoncyclic,hIntKernel,hNativeAction⟩ :=
    exists_original_adapted_relative_child_kernel W₀ R l P Aut κ hInj hSimple hDisjoint hFinite i₀
      D st A₀ M
  obtain ⟨eT,hClass,hPeriod,hKernel⟩ :=
    exists_original_adapted_ambient_kernel_periods l E C Z Aut B kept φNative i₀
      hNoncyclic hIntKernel
  let φ := φNative.comp eT.toMonoidHom
  have hφ : Surjective φ := hφNative.comp eT.surjective
  have hLengths (p : MarkedClass P) (i : Fin r) :
      (chart p).1.val i = (coord p).val.1 (kept i) := by
    have h := hReadLength (coord p) i
    rw [coord.symm_apply_apply] at h
    rw [hChartLen,h,←hKeep i,slot.symm_apply_apply]
  have hTwists (p : MarkedClass P) (i : Fin r) :
      (chart p).2.1 i = (coord p).val.2 (kept i) := by
    rw [hChartTwist,←hKeep i,slot.symm_apply_apply]
  have hKeepTwist' (p : PositiveFNDomain g n) (i : Fin r) (s : ℝ) :
      read (borderedFNTwistCoordinate (kept i) p s) = read p := by
    simpa only [keepIndex,←hKeep i,slot.symm_apply_apply] using hKeepTwist p i s
  have hWindowLength (p : MarkedClass P) :
      (fun i : Fin r => originalCompleteMarkedLength (physical i).deck p) = (chart p).1.val := by
    funext i
    exact (original_adapted_parent_coordinates_complete_length E C Z (kept i) p).trans
      (hLengths p i).symm
  have hChartInvariant (k : T) (p : MarkedClass P) :
      (chart (WPSource.move P S.markingAction k.val.val p)).1 = (chart p).1 := by
    apply Subtype.ext
    funext i
    rw [hLengths,hLengths]
    exact original_adapted_parent_action_preserves_retained_length E C Z Aut
      S.markingAction B kept k i p
  let embedAt (c : Fin Q.components) (t : Fin D.components) (h : A₀.vertexEquiv c = t) :=
    (markedChamberDeckEmbedding (M c) (sub c)).comp
      (equalSurfaceDeck (congrArg stockSurface h.symm)).toMonoidHom
  have hEmbed (t : Fin D.components) :
      J t = embedAt (V t) t (A₀.vertexEquiv.apply_symm_apply t) := by
    ext d
    change ((N t).equivalence d : PSL2) = _
    rw [hSameDeck t]
    rfl
  have hTargetMove (k : T) (f : Aut.geometricAut) (hf : mappingClassOf P Aut f = k.val.val)
      (t : Fin D.components) (x : PositiveLengths r) (ρ :
        BorderedWP.MarkedRepresentation P (fun _ => 0))
      (u v : PieceRepresentation W₀ D st x.val t)
      (hu : u.val = restrictMarkedHolonomy (J t) ρ.val)
      (hv : v.val = restrictMarkedHolonomy (J t) (BorderedWP.precompose P _ f ρ)) :
      BorderedWP.toMarkedClass v =
        BorderedWP.move (pieceReference W₀ D st t) _ ((Slices.typeSource _ _ (st t)).family.action _
          (cutLengthFace D x t).nonnegative) (φ k t) (BorderedWP.toMarkedClass u) := by
    let c := V t
    have hMove (d : Fin D.components) (h : A₀.vertexEquiv c = d)
        (u v : PieceRepresentation W₀ D st x.val d)
        (hu : u.val = restrictMarkedHolonomy (embedAt c d h) ρ.val)
        (hv : v.val = restrictMarkedHolonomy (embedAt c d h) (BorderedWP.precompose P _ f ρ)) :
        BorderedWP.toMarkedClass v =
          BorderedWP.move (pieceReference W₀ D st d) _ ((Slices.typeSource _ _ (st
            d)).family.action _
            (cutLengthFace D x d).nonnegative) (φ k d) (BorderedWP.toMarkedClass u) := by
      subst d
      exact hNativeAction (eT k) f (hf.trans (hClass k).symm) c
        ((Slices.typeSource _ _ (st (A₀.vertexEquiv c))).family.action _
          (cutLengthFace D x (A₀.vertexEquiv c)).nonnegative) ρ.val u v hu hv
    rw [hEmbed t] at hu hv
    exact hMove t (A₀.vertexEquiv.apply_symm_apply t) u v hu hv
  have hPrim : κ = prescribedNativeTuple R.val l physical :=
    (original_adapted_prescribed_native_tuple R l P E kept).symm
  have hNativeRead : OriginalNativeMarkedWindowCoordinates Ambient hc W₀ Slices hg D st
      l κ hInj hSimple hDisjoint A₀ U :=
    ⟨hULength,fun t => ⟨N t,hLabel t,hCore t,hJoint t⟩⟩
  obtain ⟨Iref,hWindow⟩ :=
    exists_original_marked_window_child_map_of_native_measured_coordinates Ambient hc W₀
      Slices hg D st
      l κ hInj hSimple hDisjoint physical hPhysical hPrim A₀ U hNativeRead β hLabels
  let _ : Countable (MappingClass P Aut) := S.sourceMarkingGroup_countable
  let _ : MulAction (MappingClass P Aut) (MarkedClass P) := S.markingAction.action
  have hFibre (f : MarkedClass P → ℝ≥0∞) (hf : Measurable f)
      (hi : ∀ (k : T) p, f (WPSource.move P S.markingAction k.val.val p) = f p)
      (w : MarkedClass P → ℝ≥0∞) (hw : Measurable w)
      (hwNorm : ∀ p : MarkedClass P, (∑' k : T, w (k • p)) = 1)
      (x : PositiveLengths r) :
      (∫⁻ z : (Fin r → ℝ) × CutFNPositiveChildren D, f (chart.symm (x,z)) *
        w (chart.symm (x,z)) ∂volume.prod (Measure.pi fun c =>
          positiveCoordinateMeasure (D.genus c) (D.boundaryCount c))) =
      ∫⁻ t in physicalTwistBox x, ∫⁻ y : PieceTuple (G := G) D x.val,
        f (chart.symm (x,t,jointTwistCoordinates W₀ Slices D st x y)) ∂pieceWP (G :=
          G) D x.val := by
    let Cx (c : Fin D.components) := ((Slices.typeSource _ _ (st c)).family.coordinates _
      (cutLengthFace D x c).nonnegative).chart
    have hChild (k : T) (t : Fin r → ℝ)
        (y : ∀ c : Fin D.components,
          BorderedWP.MarkedClass (pieceReference W₀ D st c) (D.boundaryLengths x.val c))
        (c : Fin D.components) :
        let p := chart.symm (x,(t,fun d => Cx d (y d)))
        (Cx c).symm ((chart (WPSource.move P S.markingAction k.val.val p)).2.2 c) =
          BorderedWP.move (pieceReference W₀ D st c) _ ((Slices.typeSource _ _ (st
            c)).family.action _
            (cutLengthFace D x c).nonnegative) (φ k c) (y c) := by
      intro p
      let z : CutFNPositiveChildren D := fun d => Cx d (y d)
      let q := WPSource.move P S.markingAction k.val.val p
      have hpChart : chart p = (x,(t,z)) := chart.apply_symm_apply _
      have hqLen : (chart q).1 = x := (hChartInvariant k p).trans (congrArg Prod.fst hpChart)
      obtain ⟨ρ,hρ⟩ := Quot.exists_rep (Z.marked.symm p)
      have hρ' : BorderedWP.toMarkedClass ρ = Z.marked.symm p := hρ
      have hp : Z.marked (BorderedWP.toMarkedClass ρ) = p :=
        (congrArg Z.marked hρ').trans (Z.marked.apply_symm_apply p)
      let _ := Aut.inner_normal
      obtain ⟨f,hf⟩ := QuotientGroup.mk_surjective k.val.val
      have hf' : mappingClassOf P Aut f = k.val.val := hf
      have hq :
          Z.marked (BorderedWP.move P _ B (mappingClassOf P Aut f)
            (BorderedWP.toMarkedClass ρ)) = q := by
        rw [original_zero_slice_marked_move Z Aut S.markingAction B,hf',hp]
      have hpRead : U (Z.marked (BorderedWP.toMarkedClass ρ)) =
          markedCutOfJointCoordinates W₀ Slices D st x z := by
        rw [hp,hChartRead,hpChart]
      have hqRead : U
          (Z.marked (BorderedWP.move P _ B (mappingClassOf P Aut f) (BorderedWP.toMarkedClass ρ))) =
          markedCutOfJointCoordinates W₀ Slices D st x (chart q).2.2 := by
        rw [hq,hChartRead,hqLen]
      have hRead := original_measured_child_fibre_readout W₀ Slices D st Z Aut B U c
        (J c) (hRep c) x f (φ k c) ρ z (chart q).2.2 hpRead hqRead (hTargetMove k f hf' c x ρ)
      change (Cx c).symm ((chart q).2.2 c) =
        BorderedWP.move (pieceReference W₀ D st c) _ ((Slices.typeSource _ _ (st c)).family.action _
          (cutLengthFace D x c).nonnegative) (φ k c) ((Cx c).symm (Cx c (y c))) at hRead
      exact hRead.trans (congrArg
        (BorderedWP.move (pieceReference W₀ D st c) _ ((Slices.typeSource _ _ (st
          c)).family.action _
          (cutLengthFace D x c).nonnegative) (φ k c)) ((Cx c).symm_apply_apply (y c)))
    exact lintegral_decorated_adapted_measured_fibre W₀ Slices D st E C Z Aut
      S.markingAction B kept chart U x φ hφ
      hLengths hTwists hChartChild hKeepTwist' hPeriod hKernel hChild w hw hwNorm f hf hi
  refine ⟨E,B₀,kept,chart,hPhysical,⟨Iref⟩,hChart,?_,?_,hWindowLength,?_,hFibre⟩
  · intro p i
    rw [←hTop]
    exact hLengths p i
  · intro p i
    rw [←hTop]
    exact hTwists p i
  · rw [← funext hChartRead]
    exact hWindow

end WP.V5.GenuineChildCut
