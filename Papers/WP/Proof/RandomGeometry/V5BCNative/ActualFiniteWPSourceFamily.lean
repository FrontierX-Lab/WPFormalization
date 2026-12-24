import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteWPSourceMarking

/-! The finite family marks every point of one strict shape in the
same original WP marked space, and has literal labelled quotients. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped MatrixGroups UpperHalfPlane
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Joint WP.V5.Local.Representation
open WP.V5.Local.WPSource WP.V5.Local.CoreMarking WP.V5.Local.MarkedReference
open WP.V5.Brownian.BC.Geometry WP.V5.Brownian.BC.OpeningHead

namespace WP.V5.Brownian.BC.FiniteForestGeometry

open Common VertexRoot

private def finiteShapeRebasedRepresentation {s : Shape} {x y : Coordinates s}
    (R : FiniteRealization ⟨s, x⟩) (S : FiniteRealization ⟨s, y⟩) (T : CofiniteSurfaceGroup)
    (E : Deck T.val ≃* Deck (openingOldReference R).val) : Representation T :=
  ⟨(actualFiniteCommonShapeRepresentation x y R S).hom.comp E.toMonoidHom⟩

private theorem finite_shape_rebased_representation_range {s : Shape} {x y : Coordinates s}
    (R : FiniteRealization ⟨s, x⟩) (S : FiniteRealization ⟨s, y⟩) (T : CofiniteSurfaceGroup)
    (E : Deck T.val ≃* Deck (openingOldReference R).val) :
    (finiteShapeRebasedRepresentation R S T E).hom.range = Deck (openingOldReference S).val := by
  change ((actualFiniteCommonShapeRepresentation x y R S).hom.comp E.toMonoidHom).range = _
  rw [MonoidHom.range_comp,MonoidHom.range_eq_top.mpr E.surjective,Subgroup.map_top,
    actual_finite_common_shape_representation_range]

private def finiteShapeRebasedMarking {s : Shape} {x y : Coordinates s}
    (hx : StrictAdmissible 0 s x) (hy : StrictAdmissible 0 s y)
    [Fintype (Vertex (.inl ⟨s, x⟩))] [Fintype (Vertex (.inl ⟨s, y⟩))]
    (R : ActualFiniteNormalizedRealization ⟨⟨s, x⟩, hx⟩)
    (S : ActualFiniteNormalizedRealization ⟨⟨s, y⟩, hy⟩)
    (hMark : HasGeometricMarking (openingOldReference R.val)
      (actualFiniteCommonShapeRepresentation x y R.val S.val)) (T : CofiniteSurfaceGroup)
    (P : PeripheralSystem T.val (s.numLeaves + 2))
    (E : Deck T.val ≃* Deck (openingOldReference R.val).val) (ρ : MarkedRepresentation P)
    (hE : ∀ a, ρ.val.hom a = (E a : PSL2)) : MarkedRepresentation P := by
  let η := finiteShapeRebasedRepresentation R.val S.val T E
  let Q := openingOldReference S.val
  let σ := actualFiniteCommonShapeMarkedRepresentationOfGeometricMarking hx hy R S hMark
  have hRange : η.hom.range = Deck Q.val :=
    finite_shape_rebased_representation_range R.val S.val T E
  have hD : DiscreteTopology η.hom.range := hRange.symm ▸ Q.val.property.1
  have hTF : WP.V5.Local.TorsionFree η.hom.range := hRange.symm ▸ Q.val.property.2
  have hImg : representationImage T η hD hTF = Q.val := by
    apply Subtype.ext
    apply congrArg SubgroupState.mk
    apply ClosedSubgroup.ext
    exact congrArg (fun h : Subgroup PSL2 => (h : Set PSL2)) hRange
  refine ⟨η,⟨σ.property.faithful.comp E.injective,hD,hTF,hImg.symm ▸ Q.property,?_,?_⟩⟩
  · intro a
    change IsParabolicPSL (σ.val.hom (E a)) ↔ IsParabolicPSL (a : PSL2)
    rw [σ.property.typePreserving,←hE,ρ.property.typePreserving]
  · obtain ⟨f,hf,hfEq⟩ := ρ.property.marking
    obtain ⟨g,hg,hgEq⟩ := σ.property.marking
    refine ⟨f.trans g,plane_isotopicToIdentity_composition hf hg,?_⟩
    intro a z
    change g (f ((a : PSL2) • z)) = σ.val.hom (E a) • g (f z)
    rw [hfEq,hE,hgEq]

/-- The original word family transported to one fixed labelled marked reference. -/
def actualFiniteWPSourceFixedMarkedShape {s : Shape} {x y : Coordinates s}
    (hx : StrictAdmissible 0 s x) (hy : StrictAdmissible 0 s y)
    [Fintype (Vertex (.inl ⟨s, x⟩))] [Fintype (Vertex (.inl ⟨s, y⟩))]
    (R : ActualFiniteNormalizedRealization ⟨⟨s, x⟩, hx⟩)
    (S : ActualFiniteNormalizedRealization ⟨⟨s, y⟩, hy⟩)
    {T : CofiniteSurfaceGroup} {P : PeripheralSystem T.val (s.numLeaves + 2)}
    (E : Deck T.val ≃* Deck (openingOldReference R.val).val) (ρ : MarkedRepresentation P)
    (hE : ∀ a, ρ.val.hom a = (E a : PSL2)) : MarkedRepresentation P :=
  finiteShapeRebasedMarking hx hy R S
    (actual_finite_common_shape_has_geometric_marking x y hx hy R.val S.val) T P E ρ hE

/-- The fixed marked reference reads the literal finite source words at every strict point. -/
theorem actual_finite_wp_source_fixed_marked_shape_hom {s : Shape} {x y : Coordinates s}
    (hx : StrictAdmissible 0 s x) (hy : StrictAdmissible 0 s y)
    [Fintype (Vertex (.inl ⟨s, x⟩))] [Fintype (Vertex (.inl ⟨s, y⟩))]
    (R : ActualFiniteNormalizedRealization ⟨⟨s, x⟩, hx⟩)
    (S : ActualFiniteNormalizedRealization ⟨⟨s, y⟩, hy⟩)
    {T : CofiniteSurfaceGroup} {P : PeripheralSystem T.val (s.numLeaves + 2)}
    (E : Deck T.val ≃* Deck (openingOldReference R.val).val) (ρ : MarkedRepresentation P)
    (hE : ∀ a, ρ.val.hom a = (E a : PSL2)) (d : Deck T.val) :
    (actualFiniteWPSourceFixedMarkedShape hx hy R S E ρ hE).val.hom d =
      (actualFiniteCommonShapeRepresentation x y R.val S.val).hom (E d) := rfl

/-- The exact marked shape transports the full physical deck image
and any fixed ordering of its named positive peripheral words. -/
theorem actual_finite_wp_source_fixed_marked_shape_geometry {s : Shape} {x y : Coordinates s}
    (hx : StrictAdmissible 0 s x) (hy : StrictAdmissible 0 s y)
    [Fintype (Vertex (.inl ⟨s, x⟩))] [Fintype (Vertex (.inl ⟨s, y⟩))]
    (R : ActualFiniteNormalizedRealization ⟨⟨s, x⟩, hx⟩)
    (S : ActualFiniteNormalizedRealization ⟨⟨s, y⟩, hy⟩)
    {T : CofiniteSurfaceGroup} {P : PeripheralSystem T.val (s.numLeaves + 2)}
    (E : Deck T.val ≃* Deck (openingOldReference R.val).val) (ρ : MarkedRepresentation P)
    (hE : ∀ a, ρ.val.hom a = (E a : PSL2)) (p : Equiv.Perm (Fin (s.numLeaves + 2)))
    (hL : ∀ j, IsConj (E (P.generator j)) (R.val.cusps.peripheral.generator (p j))) :
    let σ := actualFiniteWPSourceFixedMarkedShape hx hy R S E ρ hE
    σ.val.hom.range = Deck (openingOldReference S.val).val ∧
      ∀ j, ∃ b : Deck (openingOldReference S.val).val,
        σ.val.hom (P.generator j) =
          (b : PSL2) * (S.val.cusps.peripheral.generator (p j) : PSL2) * (b : PSL2)⁻¹ := by
  intro σ
  refine ⟨finite_shape_rebased_representation_range R.val S.val T E,fun j => ?_⟩
  obtain ⟨c,hc⟩ := isConj_iff.mp (hL j)
  let J := actualFiniteCommonShapeDeckChange x y R.val S.val
  have hP := actual_finite_common_shape_deck_change_peripherals hx hy R S (p j)
  have he := congrArg J hc
  push_cast [map_mul,map_inv] at he
  rw [hP] at he
  refine ⟨(J c)⁻¹,?_⟩
  change (J (E (P.generator j)) : PSL2) = _
  rw [←he,Subgroup.coe_inv,Subgroup.coe_mul,Subgroup.coe_mul,Subgroup.coe_inv]
  group

variable {Ψ : WP.PsiTheory} {G : WP.External.WeilPeterssonGeometry Ψ}
  {H : WP.External.HyperbolicCurveGeometry G}
  {A : WP.External.HyperbolicPacking.AmbientRealization H}
  {hcomplete : CompleteAmbient A} {B : SourceBundle A hcomplete}

set_option maxHeartbeats 1000000 in
-- The same original deck basis enters both the source and each marked fibre.
/-- Every strict point of a fixed actual finite shape can be put in the
same original WP marked space. The family is continuous before quotienting,
and its projections agree with the prescribed physical deck and cusp labels. -/
theorem exists_actual_finite_wp_marked_shape_family_of_geometric_marking {s : Shape}
    (x : Coordinates s) (hx : StrictAdmissible 0 s x)
    (inst : ∀ y : Coordinates s, Fintype (Vertex (.inl ⟨s, y⟩)))
    (R : @ActualFiniteNormalizedRealization ⟨⟨s, x⟩, hx⟩ (inst x))
    (S : ∀ y : {y : Coordinates s // StrictAdmissible 0 s y},
      @ActualFiniteNormalizedRealization ⟨⟨s, y.val⟩, y.property⟩ (inst y.val))
    (hMark : ∀ y : {y : Coordinates s // StrictAdmissible 0 s y},
      HasGeometricMarking (openingOldReference R.val)
        (actualFiniteCommonShapeRepresentation x y.val R.val (S y).val))
    {hs : WP.Stable 0 (s.numLeaves + 2)} (W : ClassicalWPTypeSource B 0 (s.numLeaves + 2) hs) :
    ∃ f : {y : Coordinates s // StrictAdmissible 0 s y} →
        MarkedRepresentation W.referencePeripheral,
      Continuous f ∧ ∀ y,
        (f y).val.hom.range = Deck (openingOldReference (S y).val).val ∧
        ∀ j, ∃ b : Deck (openingOldReference (S y).val).val,
          (f y).val.hom (W.referencePeripheral.generator j) =
            (b : PSL2) * ((S y).val.cusps.peripheral.generator j : PSL2) * (b : PSL2)⁻¹ := by
  obtain ⟨E,ρ,hE,hL⟩ := exists_actual_finite_wp_reference_marking R.val W
  let f (y : {y : Coordinates s // StrictAdmissible 0 s y}) :=
    @finiteShapeRebasedMarking s x y.val hx y.property (inst x) (inst y.val) R (S y) (hMark y)
      W.reference W.referencePeripheral E ρ hE
  refine ⟨f,?_,fun y =>
    ⟨finite_shape_rebased_representation_range R.val (S y).val W.reference E,?_⟩⟩
  · apply Continuous.subtype_mk
    apply continuous_induced_rng.mpr
    apply continuous_pi
    intro d
    change Continuous (fun y =>
      (actualFiniteCommonShapeRepresentation x y.val R.val (S y).val).hom (E d))
    have h := continuous_actual_finite_common_shape_representation x R.val (fun y => (S y).val)
    let eval (a : Representation (openingOldReference R.val))
        (b : Deck (openingOldReference R.val).val) := a.hom b
    have hEval : Continuous eval := continuous_induced_dom
    exact (continuous_apply (E d)).comp (hEval.comp h)
  · intro j
    obtain ⟨c,hc'⟩ := isConj_iff.mp (hL j)
    let J := actualFiniteCommonShapeDeckChange x y.val R.val (S y).val
    have hP := @actual_finite_common_shape_deck_change_peripherals s x y.val hx y.property
      (inst x) (inst y.val) R (S y) j
    have he := congrArg J hc'
    push_cast [map_mul,map_inv] at he
    rw [hP] at he
    refine ⟨(J c)⁻¹,?_⟩
    change (J (E (W.referencePeripheral.generator j)) : PSL2) = _
    rw [←he,Subgroup.coe_inv,Subgroup.coe_mul,Subgroup.coe_mul,Subgroup.coe_inv]
    group

/-- Every strict point of a fixed actual finite shape can be put in the
same original WP marked space. The family is continuous before quotienting,
and its projections agree with the prescribed physical deck and cusp labels. -/
theorem exists_actual_finite_wp_marked_shape_family {s : Shape}
    (hc : ClassicalOrientedFiniteEndsMarking) (x : Coordinates s) (hx : StrictAdmissible 0 s x)
    (inst : ∀ y : Coordinates s, Fintype (Vertex (.inl ⟨s, y⟩)))
    (R : @ActualFiniteNormalizedRealization ⟨⟨s, x⟩, hx⟩ (inst x))
    (S : ∀ y : {y : Coordinates s // StrictAdmissible 0 s y},
      @ActualFiniteNormalizedRealization ⟨⟨s, y.val⟩, y.property⟩ (inst y.val))
    {hs : WP.Stable 0 (s.numLeaves + 2)} (W : ClassicalWPTypeSource B 0 (s.numLeaves + 2) hs) :
    ∃ f : {y : Coordinates s // StrictAdmissible 0 s y} →
        MarkedRepresentation W.referencePeripheral,
      Continuous f ∧ ∀ y,
        (f y).val.hom.range = Deck (openingOldReference (S y).val).val ∧
        ∀ j, ∃ b : Deck (openingOldReference (S y).val).val,
          (f y).val.hom (W.referencePeripheral.generator j) =
            (b : PSL2) * ((S y).val.cusps.peripheral.generator j : PSL2) * (b : PSL2)⁻¹ := by
  exact exists_actual_finite_wp_marked_shape_family_of_geometric_marking x hx inst R S
    (fun y => (@actualFiniteCommonShapeMarkedRepresentation s x y.val hc hx y.property
      (inst x) (inst y.val) R (S y)).property.marking) W

/-- The actual finite tiled marking gives a continuous native family in the original WP space. -/
theorem exists_actual_finite_wp_native_marked_shape_family {s : Shape}
    (x : Coordinates s) (hx : StrictAdmissible 0 s x)
    (inst : ∀ y : Coordinates s, Fintype (Vertex (.inl ⟨s, y⟩)))
    (R : @ActualFiniteNormalizedRealization ⟨⟨s, x⟩, hx⟩ (inst x))
    (S : ∀ y : {y : Coordinates s // StrictAdmissible 0 s y},
      @ActualFiniteNormalizedRealization ⟨⟨s, y.val⟩, y.property⟩ (inst y.val))
    {hs : WP.Stable 0 (s.numLeaves + 2)} (W : ClassicalWPTypeSource B 0 (s.numLeaves + 2) hs) :
    ∃ f : {y : Coordinates s // StrictAdmissible 0 s y} →
        MarkedRepresentation W.referencePeripheral,
      Continuous f ∧ ∀ y,
        (f y).val.hom.range = Deck (openingOldReference (S y).val).val ∧
        ∀ j, ∃ b : Deck (openingOldReference (S y).val).val,
          (f y).val.hom (W.referencePeripheral.generator j) =
            (b : PSL2) * ((S y).val.cusps.peripheral.generator j : PSL2) * (b : PSL2)⁻¹ := by
  exact exists_actual_finite_wp_marked_shape_family_of_geometric_marking x hx inst R S
    (fun y => actual_finite_common_shape_has_geometric_marking x y.val hx y.property
      R.val (S y).val) W

end WP.V5.Brownian.BC.FiniteForestGeometry
