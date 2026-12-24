import Papers.WP.Proof.Local.BorderedSource.CoreCoordinates
import Papers.WP.Proof.Geometry.ActualCoreDoubleSeam.Factories
import Papers.WP.Proof.Local.NativeCoreDeck.Generic
import Papers.WP.Proof.Spectral.Joint.LiftCompatibility
import Papers.WP.Proof.Geometry.FinitelyGeneratedCore.Geometry

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups
open Set MeasureTheory

namespace WP.V5.Local.BorderedSource
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.BorderedWP WP.V5.Local.NativeCoreDeck WP.V5.Stage1
open WP.V5.Task2.CriticalMoving.Joint
open WP.Geometry.HyperbolicModel ConvexDomain PrimitiveAxisBridge
open WP.External.HyperbolicPacking

variable (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ))
local instance : IsCancelSMul (Deck Γ) ℍ := CoherentLift.native_free_of_torsionFree (Deck Γ) Γ.property.2
local instance : DiscreteTopology l.group := CoherentLift.lift_discrete (Deck Γ) l
local instance : IsCancelSMul l.group ℍ := CoherentLift.lift_free (Deck Γ) l
local notation "K" => CoreCover.coreDomain (Deck Γ)
local notation "hi" => FGCore.core_invariant (Deck Γ) l
local notation "hc" => CoreCover.coreDomain_closed (Deck Γ)
local notation "hv" => CoreCover.coreDomain_convex (Deck Γ)

private theorem liftForward_core_preimage :
    liftForward Γ l ⁻¹' convexCoreRegion Γ = imageDomain l.group K := by
  have he : liftForward Γ l '' imageDomain l.group K = convexCoreRegion Γ := by
    unfold convexCoreRegion imageDomain
    rw [image_image]
    rfl
  rw [← he, preimage_image_eq _ (liftForward_bijective Γ l).injective]

private theorem markedDeck_image :
    DeckGroup l.group = (Deck Γ).map pslToIsometryHom := by
  ext a
  constructor
  · rintro ⟨b, rfl⟩
    exact ⟨l.equivalence b, (l.equivalence b).property, lifted_deck_isometry (Deck Γ) l b⟩
  · rintro ⟨b, hb, rfl⟩
    let q : Deck Γ := ⟨b, hb⟩
    let a := l.equivalence.symm q
    refine ⟨a, ?_⟩
    have he : l.equivalence a = q := l.equivalence.apply_symm_apply q
    rw [← lifted_deck_isometry (Deck Γ) l a, he]

/-- The canonical partial SL quotient is the original marked PSL core,
including the physical area of every measurable subset. -/
def canonicalCoreCoordinates
    (hΓ : QuotientGeometrySpecification Γ)
    (ho : (interior K).Nonempty) (hgeo : LocallyGeodesicBoundary K)
    (hf : OrbitSurface.area l.group (imageDomain l.group K) ≠ ⊤) :
    CoreCoordinateRealization (ConvexDomain.quotientSurface l.group K hi hc hv ho hgeo hf) Γ := by
  let S := ConvexDomain.quotientSurface l.group K hi hc hv ho hgeo hf
  let := metricSpaceFromSpecification Γ hΓ
  let e := liftEquiv Γ l
  have hpre := liftForward_core_preimage Γ l
  have hmem (x : OrbitSurface l.group) :
      x ∈ imageDomain l.group K ↔ e x ∈ convexCoreRegion Γ :=
    Set.ext_iff.mp hpre x |>.symm
  let E : S.Point ≃ CorePoint Γ := e.subtypeEquiv hmem
  let Em : S.Point ≃ᵐ CorePoint Γ :=
    ⟨E, (liftForward_measurable Γ l).comp measurable_subtype_coe |>.subtype_mk,
      (liftEquiv_symm_continuous Γ l).measurable.comp measurable_subtype_coe |>.subtype_mk⟩
  have hIso : Isometry E.symm := by
    apply Isometry.of_dist_eq
    intro x y
    change dist (E.symm x).val (E.symm y).val = dist x.val y.val
    rw [installed_dist_eq Γ hΓ, lift_distance Γ l]
    have hval (t : CorePoint Γ) : (liftEquiv Γ l) (E.symm t).val = t.val :=
      congrArg Subtype.val (E.apply_symm_apply t)
    rw [hval, hval]
  have hCore : MeasurableSet (convexCoreRegion Γ) := by
    have he : (liftHomeomorph Γ l) '' imageDomain l.group K = convexCoreRegion Γ := by
      change liftForward Γ l '' imageDomain l.group K = _
      rw [← hpre, image_preimage_eq _ (liftForward_bijective Γ l).surjective]
    rw [← he]
    exact ((liftHomeomorph Γ l).isClosedMap _ (imageDomain_closed l.group K hi hc)).measurableSet
  have hPres : MeasurePreserving E S.area (coreArea Γ) := by
    refine ⟨Em.measurable, ?_⟩
    ext t ht
    change (Measure.map Em S.area) t = _
    rw [Measure.map_apply Em.measurable ht]
    change canonicalArea l.group K (E ⁻¹' t) = coreArea Γ t
    rw [canonicalArea_apply l.group K hi hc, coreArea, comap_subtype_coe_apply hCore]
    have hset : Subtype.val '' (E ⁻¹' t) = liftForward Γ l ⁻¹' (Subtype.val '' t) := by
      ext x
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨E z, hz, rfl⟩
      · rintro ⟨z, hz, hEq⟩
        have hx : x ∈ imageDomain l.group K := by
          apply (hmem x).mpr
          change liftForward Γ l x ∈ convexCoreRegion Γ
          rw [← hEq]
          exact z.property
        refine ⟨⟨x, hx⟩, ?_, rfl⟩
        change E ⟨x, hx⟩ ∈ t
        exact (Subtype.ext hEq : z = E ⟨x, hx⟩) ▸ hz
    rw [hset]
    exact (liftForward_measurePreserving Γ l hΓ).measure_preimage_emb
      (liftHomeomorph Γ l).toMeasurableEquiv.measurableEmbedding _
  refine ⟨hΓ, hCore, 1, ?_, ?_, E.symm, hIso, ?_, MeasurePreserving.symm Em hPres⟩
  · change DeckGroup l.group =
        ((Deck Γ).map (MulAut.conj (1 : PSL2)).toMonoidHom).map pslToIsometryHom
    rw [markedDeck_image Γ l]
    congr 1
    ext a
    change a ∈ Deck Γ ↔ ∃ b ∈ Deck Γ, (1 : PSL2) * b * 1⁻¹ = a
    simp
  · change K = (fun z : ℍ => (1 : PSL2) • z) '' K
    simp only [one_smul, image_id']
  · intro z hz
    apply E.injective
    rw [E.apply_symm_apply]
    apply Subtype.ext
    change projection Γ z = liftForward Γ l ((S.project ((1 : PSL2) • z)).val)
    rw [one_smul, quotientSurface_projection_value l.group K hi hc hv ho hgeo hf z hz]
    rfl

end WP.V5.Local.BorderedSource
