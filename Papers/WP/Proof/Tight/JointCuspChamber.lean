import Papers.WP.Proof.Local.GenuineCutModuli.ActualPositiveMeasuredChildren

/-! Keep the actual labelled component marking in the measured positive cut.
This is the positive chart construction of ActualPositiveMeasuredChildren
with an extra conclusion identifying its homomorphisms. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
open Set Function MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal BigOperators

namespace WP.V5.GenuineChildCut.CuspChamber

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.Statements WP.V5.Local.CutNielsen WP.V5.Local.CosetUnfolding
open WP.V5.Local.CutTree WP.V5.Local.BorderedSource
open WP.V5.Local.MarkedReference WP.V5.Stage1.DisjointCarriers
open WP.V5.Spectral.ActualCuspCountProof
open WP.V5.BoundaryRelabelProposal WP.V5.Local.CoreMarking WP.V5.ActualCutFibre WP.V5.ReindexedCut
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut
open WP.Geometry.HyperbolicCusps

open WP.V5.Local.CuspLabels

universe u v w
section Tracking
variable {Ψ : PsiTheory} {WPG : WeilPeterssonGeometry.{u, v} Ψ}
  {H : HyperbolicCurveGeometry.{u, v, w} WPG} {Ambient : AmbientRealization H}
  {hc : CompleteAmbient Ambient} {SB : SourceBundle Ambient hc} (W : ClassicalWPSource SB)

variable (R : CofiniteSurfaceGroup) (l : SL2Lift (Deck R.val))
  [DiscreteTopology l.group] [IsCancelSMul l.group ℍ] {n r k : ℕ}
  (P : PeripheralSystem R.val n) (κ : Fin r → Classes.Primitive l.group) (hi : Injective κ)
  (hs : ∀ i, InjOn (WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group ∘
    (Classes.representative l.group (κ i)).axis) (Ico 0 (Classes.length l.group (κ i))))
  (hd : ∀ i j, i ≠ j → Disjoint (Classes.trace l.group (κ i)) (Classes.trace l.group (κ j)))
  (hf : WP.Geometry.HyperbolicModel.OrbitSurface.area l.group univ ≠ ⊤)
  (ι : Fin k ↪ Fin r) (D : MulticurveCutData n k) (st : ∀ c, Stable (D.genus c) (D.boundaryCount c))

local notation "Γ" => R.val
local notation "β" => peripheralCuspClassEquiv Γ l P
local notation "gi" => hi.comp ι.injective
local notation "gs" => fun i : Fin k => hs (ι i)
local notation "gd" => fun (i j : Fin k) h => hd (ι i) (ι j) (ι.injective.ne h)
local notation "Q" => cutData l.group (κ ∘ ι) gi gs gd hf β
local notation "S" c:max => W.typeData (D.genus c) (D.boundaryCount c) (st c)
local notation "E" => orderedCut l.group (κ ∘ ι)
local notation "z" c:max =>
  FiniteCut.GlobalFactory.lift l.group E ((componentEquiv l.group (κ ∘ ι) gi gs gd hf β).symm c)
local notation "G₀" c:max => cutSurface Γ l E (z c)
local notation "L" c:max => orderedNativeMixedLift R l (κ ∘ ι) gi gs gd hf β c
local notation "hSub" c:max => original_finite_cut_deck_inclusion R l E (z c) (G₀ c) (L c) rfl
local notation "ce" c:max => (Fintype.equivFin {j : Fin n // (Q).cuspVertex j = c}).symm
local notation "be" c:max => (Fintype.equivFin {i : Fin k × Fin 2 // (Q).edgeVertex i = c}).symm
local notation "PC" c:max => orderedNativeMixedCusps R l (κ ∘ ι) gi gs gd hf β c (ce c)
local notation "PB" c:max => orderedNativeMixedBoundary R l (κ ∘ ι) gi gs gd hf β c (be c)

def Identified (j : ∀ t : Fin D.components, Deck (S t).reference.val →* Deck Γ) : Prop :=
  ∃ A : (Q).Isomorphism D, ∀ t : Fin D.components,
    let c := A.vertexEquiv.symm t
    ∃ N : CoreMarking (S t).reference (G₀ c)
        (reindexPeripheral (S t).referencePeripheral
          ((originalPieceCuspWallOrder Q c).trans ((A.symm.boundaryIndexEquiv t).symm)))
        (PC c) (PB c),
      j t = markedChamberDeckEmbedding N (hSub c)

end Tracking

set_option maxHeartbeats 3500000 in
-- The parent and child charts, twist periods and relative kernels share dependent indices.
set_option maxRecDepth 6500 in
-- The inherited marking is represented by the complete adapted pants refinement.
theorem chart
    {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u, v} Ψ}
    {H : HyperbolicCurveGeometry.{u, v, w} G} {Ambient : AmbientRealization H}
    {hc : CompleteAmbient Ambient} {SB : SourceBundle Ambient hc}
    (W₀ : ClassicalWPSource SB) (Slices : ClassicalBorderedSlices W₀)
    {g n r : ℕ} (D : MulticurveCutData n r) (st : ∀ c, Stable (D.genus c) (D.boundaryCount c))
    (hg : Stable g n) (i₀ : Fin r)
    (hConn : D.ConnectedWithin Finset.univ)
    (hEuler : (∑ c, D.genus c) + r + 1 = g + D.components)
    (l : SL2Lift (Deck (W₀.typeData g n hg).reference.val))
    [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    {Z₀ : Set (Fin n)} (L : LengthFace n Z₀) :
    let S := W₀.typeData g n hg
    let R := S.reference
    let P := S.referencePeripheral
    let Aut := S.markingGroup
    let B := (Slices.typeSource g n hg).family.action L.val L.nonnegative
    let K := fun t => W₀.typeData (D.genus t) (D.boundaryCount t) (st t)
    let Y := PositiveLengths r × ((Fin r → ℝ) × CutFNPositiveChildren D)
    ∃ (E : ReferencePants R P g) (C : MeasurablePhysicalFNCoordinates E L.val)
      (kept : Fin r ↪ Fin (pantsDimension g n))
      (chart : BorderedWP.MarkedClass P L.val ≃ᵐ Y)
      (J : ∀ t : Fin D.components, Deck (K t).reference.val →* Deck R.val),
      let a := fun i => E.axis (kept i)
      let T := referenceOrderedOrientedStabilizer Aut a
      let X := BorderedWP.MarkedRepresentation P L.val
      let pt := fun ρ : X => BorderedWP.toMarkedClass ρ
      let act := fun (k : T) (ρ : X) => (C.chart (BorderedWP.move P L.val B k.val.val (pt ρ))).val
      let shift := fun (m : Fin r → ℤ) (ρ : X) =>
        let z := (C.chart (pt ρ)).val
        (z.1,fun d => z.2 d + ∑ i : Fin r, if kept i = d then (m i : ℝ)*z.1 (kept i) else 0)
      ∃ φ : T →* (∀ t, MappingClass (K t).referencePeripheral (K t).markingGroup),
      (let F := actualReferencePantsCut R l P E
       Identified W₀ R l P F.classes F.injective F.simple F.disjoint
         (actual_reference_native_finite_area R l) kept D st J) ∧
      Surjective φ ∧
      (∀ m, ∃ k : T, φ k = 1 ∧ ∀ ρ, act k ρ = shift m ρ) ∧
      (∀ k : T, φ k = 1 → ∃ m, (∀ ρ, act k ρ = shift m ρ) ∧
        ∀ k' : T, φ k' = 1 → ∀ ρ, act k' ρ = shift m ρ → k = k') ∧
      (let κ := (actualReferencePantsCut R l P E).classes ∘ kept
       let F := actualReferencePantsCut R l P E
       Nonempty ((cutData l.group κ (F.injective.comp kept.injective)
         (fun i => F.simple (kept i)) (fun i j h => F.disjoint (kept i) (kept j)
           (kept.injective.ne h))
         (actual_reference_native_finite_area R l)
         (peripheralCuspClassEquiv R.val l P)).Isomorphism D)) ∧
      MeasurePreserving chart (BorderedWP.markedFNMeasure
        ((Slices.typeSource g n hg).family.coordinates L.val L.nonnegative))
        (positiveLengthMeasure.prod (volume.prod
          (Measure.pi fun c => positiveCoordinateMeasure (D.genus c) (D.boundaryCount c)))) ∧
      (∀ p i, (chart p).1.val i = (C.chart p).val.1 (kept i)) ∧
      (∀ p i, (chart p).2.1 i = (C.chart p).val.2 (kept i)) ∧
      (∀ (p : PositiveFNDomain g n) (i : Fin r) (s : ℝ),
        (chart (C.chart.symm (borderedFNTwistCoordinate (kept i) p s))).2.2 =
          (chart (C.chart.symm p)).2.2) ∧
      (∀ (ρ : X) (t : Fin D.components),
        let A := inheritedCutLengths D t L.val (chart (pt ρ)).1.val
        ∃ (hA : ∀ j, 0 ≤ A j) (σ : BorderedWP.MarkedRepresentation (K t).referencePeripheral A),
          σ.val = restrictMarkedHolonomy (J t) ρ.val ∧
          ((Slices.typeSource _ _ (st t)).family.coordinates A hA).chart
            (BorderedWP.toMarkedClass σ) = (chart (pt ρ)).2.2 t) ∧
      ∀ (k : T) (f : Aut.geometricAut), mappingClassOf P Aut f = k.val.val →
        ∀ (t : Fin D.components) (A : Fin (D.boundaryCount t) → ℝ) (hA : ∀ j, 0 ≤ A j)
          (ρ : X) (u v : BorderedWP.MarkedRepresentation (K t).referencePeripheral A),
          u.val = restrictMarkedHolonomy (J t) ρ.val →
          v.val = restrictMarkedHolonomy (J t) (BorderedWP.precompose P _ f ρ) →
          BorderedWP.toMarkedClass v = BorderedWP.move (K t).referencePeripheral _
            ((Slices.typeSource _ _ (st t)).family.action A hA) (φ k t)
              (BorderedWP.toMarkedClass u) := by
  classical
  let S := W₀.typeData g n hg
  let R := S.reference
  let P := S.referencePeripheral
  let Z := (Slices.typeSource g n hg).family.zero
  let stock := originalChildPantsDescriptor W₀ D st
  let fineShape := D.refineByChildren stock
  let edgeRank (c : Fin D.components) := pantsDimension (D.genus c) (D.boundaryCount c)
  obtain ⟨E, slot, hRank, e, I, hMeasure, hSlot, hNative⟩ :=
    exists_positive_adapted_reference_with_inherited_cuffs W₀ Slices hg D st
      l hConn hEuler
  let F₀ := actualReferencePantsCut R l P E
  let kept := ((D.refineKeepEdges (k := edgeRank)).trans (finCongr hRank).toEmbedding).trans
      e.symm.toEmbedding
  let κ := F₀.classes ∘ kept
  let hInj := F₀.injective.comp kept.injective
  let hSimple := fun i : Fin r => F₀.simple (kept i)
  let hDisjoint := fun (i j : Fin r) h => F₀.disjoint (kept i) (kept j) (kept.injective.ne h)
  let hFinite := actual_reference_native_finite_area R l
  let labels₀ := peripheralCuspClassEquiv R.val l P
  let Q := cutData l.group κ hInj hSimple hDisjoint hFinite labels₀
  let Dglue := nativeOrderedCutGluing l.group F₀.classes F₀.injective F₀.simple F₀.disjoint
      hFinite labels₀ kept
  obtain ⟨A₀, hParent, hFlip, hTrace⟩ := hNative
  have hKeep (i : Fin r) : slot (kept i) = Sum.inl i := by
    rw [hSlot]
    change D.refinedEdgeIndex (k := edgeRank) ((finCongr hRank).symm
      (e (e.symm ((finCongr hRank) ((D.refineKeepEdges (k := edgeRank)) i))))) = _
    rw [Equiv.apply_symm_apply, Equiv.symm_apply_apply]
    exact D.refinedEdgeIndex_keep i
  have cast_components {j k : ℕ} (D₁ : MulticurveCutData n j) (h : j = k) :
      (h ▸ D₁).components = D₁.components := by
    subst k
    rfl
  have hParent' (v : Fin (originalReferencePantsNativeDescriptor l E).components) :
      A₀.vertexEquiv (Dglue.vertexMap v) =
        (D.adaptedChildVertexEquiv stock (originalReferencePantsNativeDescriptor l E) hRank
          e I v).1 := by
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
    exists_original_child_marking_target_reindex W₀ R l P F₀.classes F₀.injective F₀.simple
      F₀.disjoint
      hFinite kept D st A₀ t (M (A₀.vertexEquiv.symm t))
  choose N hSameDeck using hTarget
  obtain ⟨C₀,_⟩ := hMeasure (fun _ => 0) (fun _ => le_rfl)
  obtain ⟨C,hC⟩ := hMeasure L.val L.nonnegative
  obtain ⟨U,hU,hRep'⟩ := exists_positive_reference_child_readout Slices R l κ hInj hSimple
    hDisjoint hFinite P D A₀ st L N
  let coord := C.chart
  have hCoord : MeasurePreserving coord (BorderedWP.markedFNMeasure
      ((Slices.typeSource g n hg).family.coordinates L.val L.nonnegative))
      (positiveCoordinateMeasure g n) := by
    rw [← hC]
    refine ⟨C.chart.measurable,?_⟩
    rw [MeasurablePhysicalFNCoordinates.measure,
      Measure.map_map C.chart.measurable C.chart.symm.measurable]
    simp
  let V (t : Fin D.components) := A₀.vertexEquiv.symm t
  let walls := orderedCut l.group κ
  let z (c : Fin Q.components) := FiniteCut.GlobalFactory.lift l.group walls
    ((componentEquiv l.group κ hInj hSimple hDisjoint hFinite labels₀).symm c)
  let Γ (c : Fin Q.components) := cutSurface R.val l walls (z c)
  let mixed (c : Fin Q.components) :=
    orderedNativeMixedLift R l κ hInj hSimple hDisjoint hFinite labels₀ c
  let sub (c : Fin Q.components) :=
    original_finite_cut_deck_inclusion R l walls (z c) (Γ c) (mixed c) rfl
  let J (t : Fin D.components) := markedChamberDeckEmbedding (N t) (sub (V t))
  let axes := nativeReferencePSLAxis R.val l ∘ κ
  let chamber (c : Fin Q.components) :=
    originalNativeRegluingChamber R l P κ hInj hSimple hDisjoint hFinite c
  let child (c : Fin Q.components) := componentSurface R.val axes (chamber c)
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
    simp only [nativeN, CoreMarking.equalSurface_equivalence, MulEquiv.trans_apply,
      equalSurfaceDeck_coe]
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
      simp only [nativeN, nativeM, CoreMarking.equalSurface_equivalence,
        MulEquiv.trans_apply, equalSurfaceDeck_coe]
      rw [hSameDeck t, hAxisCast _ _ h]
    rw [hEq]
    exact hLocalWord (V t) j
  let keepIndex (i : Fin r) := slot.symm (Sum.inl i)
  let ownIndex (t : Fin D.components) (i : Fin (edgeRank t)) := slot.symm (Sum.inr ⟨t, i⟩)
  let stockPants (t : Fin D.components) :=
    (W₀.typeData (D.genus t) (D.boundaryCount t) (st t)).pants
  let x (ρ : BorderedWP.MarkedRepresentation P L.val) (i : Fin r) :=
    physicalLength (ρ.val.hom (axes i).deck)
  have hReadLength (ρ : BorderedWP.MarkedRepresentation P L.val) (i : Fin r) :
      x ρ i = (C.chart (BorderedWP.toMarkedClass ρ)).val.1 (keepIndex i) := by
    rw [show keepIndex i = kept i from (slot.eq_symm_apply.mpr (hKeep i)).symm,C.actualLength]
    exact markedPhysicalLength_eq_of_signed_conjugate ρ.val
      (original_adapted_physical_word_eq_native R P l E (kept i))
  let read (p : PositiveFNDomain g n) := U (coord.symm p)
  have hRep (t : Fin D.components) (ρ : BorderedWP.MarkedRepresentation P L.val) := hRep' ρ t
  have hOwnCast (u t : Fin D.components) (h : u = t) (i : Fin (edgeRank t)) :
      ownIndex u ((finCongr (congrArg edgeRank h)).symm i) = ownIndex t i := by
    subst t
    rfl
  have hNativeAxis (t : Fin D.components) (i : Fin (edgeRank t)) :
      let h := A₀.vertexEquiv.apply_symm_apply t
      let j := (finCongr (congrArg edgeRank h)).symm i
      pslConjugateOrInverse (E.axis (ownIndex t i)).deck ((inc (V t)) (b (V t) j).deck) := by
    intro h j
    apply original_adapted_inherited_ambient_word R P l E kept (V t) (ownIndex t i) (b (V t)
      j) (d (V t) j)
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
            borderedFNTwistCoordinate i (read p t) (ε * s) := by
    let c := V t
    let j := (finCongr (congrArg edgeRank (A₀.vertexEquiv.apply_symm_apply t))).symm i
    let u := ownIndex t i
    have hOutside : u ∉ range kept := by
      rintro ⟨k, hk⟩
      have contradiction : Sum.inl k = Sum.inr (⟨t, i⟩ : CutFNChildSlot D) := by
        rw [←hKeep k, hk]
        exact slot.apply_symm_apply _
      cases contradiction
    have hMatch := exists_original_internal_cuff_matched_marking R.val axes (chamber c)
      (W₀.typeData (D.genus t) (D.boundaryCount t) (st t)).reference (stockAxis t i)
        ((stockPants t).sides i)
      (E.axis u) (E.sides u) (nativeN t).equivalence (nativeN t).plane (nativeN t).oriented
      (nativeN t).equivariant (b c j) (hInside c j) (hLocalTarget t i) (hNativeAxis t i)
      ((stockPants t).simple i) (original_adapted_physical_internal_simple R P l E kept u hOutside)
    obtain ⟨ε, hε, hUpdate⟩ :=
      original_inherited_physical_cuff_coordinate_covariance E (stockPants t)
      u i (J t) (by rw [hCompare t]; exact hMatch)
    refine ⟨ε, hε, ?_⟩
    exact positive_child_coordinates_update W₀ Slices D st t E C U x
      (J t) (hRep t) keepIndex hReadLength u (fun s q => borderedFNTwistCoordinate i q (ε * s))
      (fun _ hA ρ τ a b ha hb s ht => hUpdate
        ((Slices.typeSource _ _ (st t)).family.coordinates _ hA) ρ τ a b ha hb s ht)
  have hInternal (p : PositiveFNDomain g n) (t : Fin D.components) (i : Fin (edgeRank t)) :
      (read p t).val.1 i = p.val.1 (ownIndex t i) := by
    let c := V t
    let j := (finCongr (congrArg edgeRank (A₀.vertexEquiv.apply_symm_apply t))).symm i
    have hIncl := pslConjugate_inclusion (Gamma := child c) (Delta := R.val) (subgroupPSL_le
      R.val (CutTree.componentStabilizer R.val axes (chamber c)))
      (hLocalTarget t i)
    have hWord : pslConjugateOrInverse (E.axis (ownIndex t i)).deck ((J t) (stockAxis t
      i).deck) := by
      rw [hCompare t]
      exact pslConjugateOrInverse_equivalence.trans (hNativeAxis t i)
        (pslConjugateOrInverse_equivalence.symm hIncl)
    exact positive_child_coordinates_internal_length W₀ Slices D st t E C U x (J t)
      (hRep t) (ownIndex t i) i hWord p
  have hSpectator (t : Fin D.components) (i : Fin (pantsDimension g n))
      (hSpec : i ∈ range kept ∨ ∃ c : Fin Q.components, V t ≠ c ∧
        Classes.trace l.group (F₀.classes i) ⊆ ambientComponentImage l.group walls (z c))
      (p : PositiveFNDomain g n) (s : ℝ) :
      read (borderedFNTwistCoordinate i p s) t = read p t := by
    apply positive_child_coordinates_update W₀ Slices D st t E C U x
      (J t) (hRep t) keepIndex hReadLength i (fun _ v => v) _ p s
    intro _ hA ρ τ u v hu hv d ht
    rw [hCompare t] at hu hv
    have hEq := original_native_chamber_spectator_preserves_marked_readout R P l E kept (V t) i
      hSpec (nativeN t).equivalence ρ τ u v hu hv d ht
    exact congrArg (((Slices.typeSource _ _ (st t)).family.coordinates _ hA).chart) hEq.symm
  have hKeepTwist (p : PositiveFNDomain g n) (i : Fin r) (s : ℝ) :
      read (borderedFNTwistCoordinate (keepIndex i) p s) = read p := by
    funext t
    exact hSpectator t _ (Or.inl ⟨i, slot.eq_symm_apply.mpr (hKeep i)⟩) p s
  have hOther (p : PositiveFNDomain g n) (t : Fin D.components) (i : Fin (edgeRank t))
      (s : ℝ) (u : Fin D.components) (h : u ≠ t) :
      read (borderedFNTwistCoordinate (ownIndex t i) p s) u = read p u := by
    exact hSpectator u _ (Or.inr ⟨V t, A₀.vertexEquiv.symm.injective.ne h, hTrace t i⟩) p s
  choose ε hSign hOwnTwist using hOwn
  let sign (i : CutFNChildSlot D) := ε i.1 i.2
  let lengths := fun p => (cutFNPositiveCoordinates D slot p).1
  obtain ⟨Y,hY,hMeasureY⟩ := exists_actual_child_coordinate_product_readout D slot lengths read
    (measurable_fst.comp (cutFNPositiveCoordinates D slot).measurable)
    (hU.comp coord.symm.measurable) (fun _ _ => rfl) hInternal sign (fun i => hSign i.1 i.2)
    hKeepTwist (fun p c i s => hOwnTwist c i p s) hOther
  let chart := coord.trans Y
  have hApply (p : BorderedWP.MarkedClass P L.val) :
      chart p = (lengths (coord p), (fun i => (coord p).val.2 (keepIndex i),U p)) := by
    change Y (coord p) = _
    rw [congrFun hY (coord p)]
    unfold actualChildCoordinateProductReadout read
    rw [coord.symm_apply_apply]
  let Aut := S.markingGroup
  let B₀ := (Slices.typeSource g n hg).family.action (fun _ => 0) (fun _ => le_rfl)
  let B := (Slices.typeSource g n hg).family.action L.val L.nonnegative
  let physical (i : Fin r) := E.axis (kept i)
  let T := referenceOrderedOrientedStabilizer Aut physical
  obtain ⟨φNative, hφNative, hNoncyclic, hIntKernel, hNativeAction⟩ :=
    exists_original_adapted_relative_child_kernel W₀ R l P Aut κ hInj hSimple hDisjoint hFinite i₀
      D st A₀ M
  obtain ⟨eT, hClass, hPeriod, hKernel⟩ :=
    exists_positive_adapted_ambient_kernel_periods l E C₀ C Z Aut B₀ B kept φNative i₀ hNoncyclic
      hIntKernel
  let φ := φNative.comp eT.toMonoidHom
  have hφ : Surjective φ := hφNative.comp eT.surjective
  let embedAt (c : Fin Q.components) (t : Fin D.components) (h : A₀.vertexEquiv c = t) :=
    (markedChamberDeckEmbedding (M c) (sub c)).comp
      (equalSurfaceDeck (congrArg stockSurface h.symm)).toMonoidHom
  have hEmbed (t : Fin D.components) :
      J t = embedAt (V t) t (A₀.vertexEquiv.apply_symm_apply t) := by
    ext d
    change ((N t).equivalence d : PSL2) = _
    rw [hSameDeck t]
    rfl
  have hChamber : Identified W₀ R l P F₀.classes F₀.injective F₀.simple F₀.disjoint
      hFinite kept D st J := ⟨A₀, fun t => ⟨N t, rfl⟩⟩
  refine ⟨E,C,kept,chart,J,φ,hChamber,hφ,hPeriod,hKernel,⟨A₀⟩,hMeasureY.comp hCoord,
    ?_,?_,?_,?_,?_⟩
  · intro p i
    rw [hApply]
    exact congrArg (coord p).val.1 (slot.eq_symm_apply.mpr (hKeep i)).symm
  · intro p i
    rw [hApply]
    exact congrArg (coord p).val.2 (slot.eq_symm_apply.mpr (hKeep i)).symm
  · intro p i s
    rw [hApply,hApply]
    simpa only [keepIndex, ←hKeep i, slot.symm_apply_apply] using hKeepTwist p i s
  · intro ρ t
    dsimp only
    rw [hApply]
    have heq : x ρ = (lengths (coord (BorderedWP.toMarkedClass ρ))).val :=
      funext (hReadLength ρ)
    dsimp only
    rw [← heq]
    exact hRep t ρ
  intro k f hf t A hA ρ u v hu hv
  let c := V t
  have hMove (d : Fin D.components) (h : A₀.vertexEquiv c = d)
      (L' : Fin (D.boundaryCount d) → ℝ) (hL' : ∀ j, 0 ≤ L' j)
      (u v : BorderedWP.MarkedRepresentation
        (W₀.typeData _ _ (st d)).referencePeripheral L')
      (hu : u.val = restrictMarkedHolonomy (embedAt c d h) ρ.val)
      (hv : v.val = restrictMarkedHolonomy (embedAt c d h) (BorderedWP.precompose P _ f ρ)) :
      BorderedWP.toMarkedClass v =
        BorderedWP.move _ _ ((Slices.typeSource _ _ (st d)).family.action _ hL')
          (φ k d) (BorderedWP.toMarkedClass u) := by
    subst d
    exact hNativeAction (eT k) f (hf.trans (hClass k).symm) c
      ((Slices.typeSource _ _ (st (A₀.vertexEquiv c))).family.action _ hL') ρ.val u v hu hv
  rw [hEmbed t] at hu hv
  exact hMove t (A₀.vertexEquiv.apply_symm_apply t) A hA u v hu hv

end WP.V5.GenuineChildCut.CuspChamber
end
