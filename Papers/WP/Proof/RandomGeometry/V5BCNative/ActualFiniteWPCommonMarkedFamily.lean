import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteWPOrderedOriginMarking
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteWPShapeGeometricMarking
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualBCTwoLeafMarkedTwistSlope
import Papers.WP.Proof.Local.CoreMarking.OrientedFiniteEnds
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualZeroSlice
import Papers.WP.Proof.External.FiniteAreaFuchsianFiniteGeneration

/-! Every original strict finite cell admits one common marked
representation family with its literal sorted leaf labels and positive
unit origin generator. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped UpperHalfPlane MatrixGroups
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.CoreMarking
open WP.V5.Local.Joint WP.V5.Stage1.CoherentLift WP.V5.Spectral.ActualCuspCountProof
open WP.Geometry.HyperbolicModel.ConvexDomain WP.Geometry.HyperbolicCusps
open WP.V5.Brownian.BC.Geometry

namespace WP.V5.Brownian.BC.FiniteForestGeometry

open Common VertexRoot OpeningHead

/-- The literal leaf order and physical origin frame of the fixed
original finite realization. -/
abbrev ActualFiniteNormalizedRealization (t : StrictFiniteTree 0)
    [Fintype (Vertex (.inl t.val))] :=
  {R : FiniteRealization t.val // R.leafLabels = actualFiniteRootLeafLabels t.val ∧
    R.cusps.atlas.scaling (R.cusps.labels (Fin.last (t.val.1.numLeaves + 1))) =
      finiteOriginUnitRootFrameSL t}

/-- The original complete geometric producer supplies exactly this
normalized realization, including both orientation conventions. -/
theorem exists_actual_finite_normalized_realization (t : StrictFiniteTree 0)
    [Fintype (Vertex (.inl t.val))] : Nonempty (ActualFiniteNormalizedRealization t) := by
  obtain ⟨D⟩ := exists_actual_finite_developing_realization t
  obtain ⟨C,hLeaf,hC⟩ := exists_actual_finite_unit_origin_labelled_cusps t D
  let R : FiniteRealization t.val :=
    ⟨D,inferInstance,actualFiniteVertex_card t.val,C,actualFiniteRootLeafLabels t.val,
      actualFiniteRootLeafLabels_zero t.val,hLeaf,?_⟩
  · exact ⟨⟨R,rfl,hC⟩⟩
  · have h := actual_finite_origin_horocycle_normalization t D C hC
    exact (Subsingleton.elim (inferInstance : Fintype (Vertex (.inl t.val)))
      (Fintype.ofFinite (Vertex (.inl t.val)))) ▸ h

/-- One fixed normalized producer for the same original finite BC development. -/
def actualFiniteWPNormalizedRealization (t : StrictFiniteTree 0) :
    ActualFiniteNormalizedRealization t :=
  Classical.choice (exists_actual_finite_normalized_realization t)

/-- Realization of the original finite Brownian law in the normalized full chart family. -/
def actualFiniteWPNormalizedGeometrySource : ClassicalFiniteGeometrySource :=
  ⟨fun t => (actualFiniteWPNormalizedRealization t).val⟩

/-- All original labelled cusp generators are transported literally
between two markings of the same shape, including the origin. -/
theorem actual_finite_common_shape_deck_change_peripherals {s : Shape} {x y : Coordinates s}
    (hx : StrictAdmissible 0 s x) (hy : StrictAdmissible 0 s y)
    [Fintype (Vertex (.inl ⟨s, x⟩))] [Fintype (Vertex (.inl ⟨s, y⟩))]
    (R : ActualFiniteNormalizedRealization ⟨⟨s, x⟩, hx⟩)
    (S : ActualFiniteNormalizedRealization ⟨⟨s, y⟩, hy⟩) (j : Fin (s.numLeaves + 2)) :
    actualFiniteCommonShapeDeckChange x y R.val S.val (R.val.cusps.peripheral.generator j) =
      S.val.cusps.peripheral.generator j := by
  apply Subtype.ext
  refine Fin.lastCases ?_ (fun k => ?_) j
  · exact actual_finite_common_shape_representation_origin x y hx hy R.val S.val
      R.property.2 S.property.2
  · exact actual_finite_common_shape_representation_terminal x y R.val S.val
      R.property.1 S.property.1 k

set_option maxHeartbeats 1000000 in
-- The cofinite representation and its cusp count use the same fixed actual group.
/-- The original normalized family in its common reference space, from an exact geometric lift. -/
def actualFiniteCommonShapeMarkedRepresentationOfGeometricMarking {s : Shape} {x y : Coordinates s}
    (hx : StrictAdmissible 0 s x) (hy : StrictAdmissible 0 s y)
    [Fintype (Vertex (.inl ⟨s, x⟩))] [Fintype (Vertex (.inl ⟨s, y⟩))]
    (R : ActualFiniteNormalizedRealization ⟨⟨s, x⟩, hx⟩)
    (S : ActualFiniteNormalizedRealization ⟨⟨s, y⟩, hy⟩)
    (hMark : HasGeometricMarking (openingOldReference R.val)
      (actualFiniteCommonShapeRepresentation x y R.val S.val)) :
    MarkedRepresentation (R := openingOldReference R.val) R.val.cusps.peripheral := by
  let T := openingOldReference S.val
  let P : PeripheralSystem (openingOldReference R.val).val (s.numLeaves + 2) :=
    R.val.cusps.peripheral
  let Q : PeripheralSystem T.val (s.numLeaves + 2) := S.val.cusps.peripheral
  let E := actualFiniteCommonShapeDeckChange x y R.val S.val
  let ρ := actualFiniteCommonShapeRepresentation x y R.val S.val
  have hGenerators (j : Fin (s.numLeaves + 2)) : E (P.generator j) = Q.generator j :=
    actual_finite_common_shape_deck_change_peripherals hx hy R S j
  have hRange : ρ.hom.range = Deck T.val :=
    actual_finite_common_shape_representation_range x y R.val S.val
  let hD : DiscreteTopology ρ.hom.range := hRange.symm ▸ T.val.property.1
  let hTF : WP.V5.Local.TorsionFree ρ.hom.range := hRange.symm ▸ T.val.property.2
  have hImg : representationImage (openingOldReference R.val) ρ hD hTF = T.val := by
    apply Subtype.ext
    apply congrArg SubgroupState.mk
    apply ClosedSubgroup.ext
    exact congrArg (fun h : Subgroup PSL2 => (h : Set PSL2)) hRange
  have hCusps (b : Deck (openingOldReference R.val).val) :
      IsParabolicPSL (ρ.hom b) ↔ IsParabolicPSL (b : PSL2) := by
    change IsParabolicPSL (E b : PSL2) ↔ IsParabolicPSL (b : PSL2)
    rw [Q.complete (E b),P.complete b]
    change (∃ i, PowerClass (Q.generator i) (E b)) ↔ ∃ i, PowerClass (P.generator i) b
    exact exists_congr (fun j => (hGenerators j) ▸ (powerClass_equiv E (P.generator j) b))
  exact ⟨ρ,⟨Subtype.val_injective.comp E.injective,hD,hTF,hImg.symm ▸ T.property,hCusps,hMark⟩⟩

/-- The same-shape original marked representation in a single reference
space follows from the fixed physical words and the ordinary
orientation-compatible finite-ends marking theorem. -/
def actualFiniteCommonShapeMarkedRepresentation {s : Shape} {x y : Coordinates s}
    (hc : ClassicalOrientedFiniteEndsMarking)
    (hx : StrictAdmissible 0 s x) (hy : StrictAdmissible 0 s y)
    [Fintype (Vertex (.inl ⟨s, x⟩))] [Fintype (Vertex (.inl ⟨s, y⟩))]
    (R : ActualFiniteNormalizedRealization ⟨⟨s, x⟩, hx⟩)
    (S : ActualFiniteNormalizedRealization ⟨⟨s, y⟩, hy⟩) :
    MarkedRepresentation (R := openingOldReference R.val) R.val.cusps.peripheral := by
  let T := openingOldReference S.val
  let P := R.val.cusps.peripheral
  let Q := S.val.cusps.peripheral
  let E := actualFiniteCommonShapeDeckChange x y R.val S.val
  let ρ := actualFiniteCommonShapeRepresentation x y R.val S.val
  let l := S.val.cusps.lift
  let _ : DiscreteTopology l.group := S.val.cusps.discrete
  let _ : IsCancelSMul l.group ℍ := S.val.cusps.free
  have hGenerators (j : Fin (s.numLeaves + 2)) : E (P.generator j) = Q.generator j :=
    actual_finite_common_shape_deck_change_peripherals hx hy R S j
  let σ := bcOriginalIdentityMarked (R := T) Q
  let τ : BorderedWP.MarkedRepresentation (R := T) Q (fun _ => 0) :=
    ⟨σ.val,(BorderedWP.actual_zero_mixedAdmissible_iff (R := T) Q σ.val).mpr σ.property⟩
  have hCore := BorderedWP.actual_zero_mixed_core_eq_univ (R := T) Q τ
  change CoreCover.coreDomain (Deck T.val).subtype.range = univ at hCore
  rw [Subgroup.range_subtype] at hCore
  have hBoundary : boundary l.group (CoreCover.coreDomain (Deck T.val)) = ∅ := by
    rw [hCore]
    simp [boundary,imageDomain_univ]
  have hCount : Nat.card (ParabolicCuspClass l.group) +
      Nat.card (ConnectedComponents (boundary l.group (CoreCover.coreDomain (Deck T.val)))) =
        s.numLeaves + 2 := by
    rw [actual_cuspClass_card T.val l Q,hBoundary]
    refine (congrArg (fun k : ℕ => (s.numLeaves + 2) + k)
      (@Nat.card_of_isEmpty _ ⟨?_⟩)).trans (add_zero _)
    intro c
    obtain ⟨z,_⟩ := ConnectedComponents.surjective_coe c
    exact z.property
  have hRoot (T' : FiniteRealization ⟨s, x⟩) :
      (T'.cusps.peripheral.generator 0 : PSL2) = leafTranslation := by
    have h := T'.leaf_generator 0
    rw [T'.rootLabel,foldGenerator,T'.geometry.atlas.root_chart,one_mul,inv_one,mul_one] at h
    exact h
  have hRootS : (Q.generator 0 : PSL2) = leafTranslation := by
    change (S.val.cusps.peripheral.generator 0 : PSL2) = _
    have h := S.val.leaf_generator 0
    rw [S.val.rootLabel,foldGenerator,S.val.geometry.atlas.root_chart,one_mul,inv_one,mul_one] at h
    exact h
  have hMark : HasGeometricMarking (openingOldReference R.val) ρ := by
    refine hc _ P T.val l E ?_ ?_ hCount (fun j => Or.inl ?_) ⟨0,?_⟩
    · exact WP.V5.Local.ConformalWitness.OrdinaryFiniteAreaFG.finite_area_finitelyGenerated
        T.val T.property.2
    · exact deck_not_isCyclic_of_finite_area T.val T.property.2
    · rw [hGenerators]
      exact Q.parabolic j
    · rw [hGenerators,hRootS,hRoot R.val]
  exact actualFiniteCommonShapeMarkedRepresentationOfGeometricMarking hx hy R S hMark

/-- The same strict finite shape supplies its geometric marking directly from the actual tiles. -/
def actualFiniteCommonShapeNativeMarkedRepresentation {s : Shape} {x y : Coordinates s}
    (hx : StrictAdmissible 0 s x) (hy : StrictAdmissible 0 s y)
    [Fintype (Vertex (.inl ⟨s, x⟩))] [Fintype (Vertex (.inl ⟨s, y⟩))]
    (R : ActualFiniteNormalizedRealization ⟨⟨s, x⟩, hx⟩)
    (S : ActualFiniteNormalizedRealization ⟨⟨s, y⟩, hy⟩) :
    MarkedRepresentation (R := openingOldReference R.val) R.val.cusps.peripheral :=
  actualFiniteCommonShapeMarkedRepresentationOfGeometricMarking hx hy R S
    (actual_finite_common_shape_has_geometric_marking x y hx hy R.val S.val)

end WP.V5.Brownian.BC.FiniteForestGeometry
