import Papers.WP.Proof.Geometry.MarkedParabolicPants.MovingKleinCoreInterior
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.MarkedPrimitiveStability
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.LiteralSourceSurfaceLift
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.EndpointFiniteArea
import Papers.WP.Proof.Geometry.FinitelyGeneratedCore.CofiniteAmbient
import Papers.WP.Proof.Geometry.CofiniteDeckNoncyclic
import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.FunnelInfiniteArea

/-! The original physical interior of the actual moving convex core is
open through the genuine pinching endpoint. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory
open scoped MatrixGroups UpperHalfPlane NNReal Topology ENNReal

namespace WP.V5.Spectral.SchulzeExact

open WP.V5.Local WP.V5.Local.BasedCarrier WP.V5.Local.CoreCover
open WP.V5.Stage1.MarkedPantsFamilyProposal WP.V5.Spectral.FunnelWaistBorel
open WP.V5.Local.Representation WP.V5.Spectral.FunnelPingPongProof
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain

abbrev literalEffectiveCoreGroup (s : ℝ≥0) : Subgroup PSL2 :=
  (sourceGroup s).map (QuotientGroup.mk' (Subgroup.center SL(2, ℝ)))

/-- The marked word giving any actual axial point persists near the given
waist, so the actual convex core interior is jointly open in physical lifts. -/
theorem isOpen_literal_moving_core_interior :
    IsOpen {p : ℝ≥0 × ℍ | p.2 ∈ interior (coreDomain (literalEffectiveCoreGroup p.1))} := by
  rw [isOpen_iff_mem_nhds]
  rintro ⟨s₀,z₀⟩ hz₀
  apply actual_core_interior_open_near_parameter (Γ := literalEffectiveCoreGroup) ?_ hz₀
  intro x hx
  obtain ⟨γ,hγ⟩ := mem_iUnion.mp hx
  obtain ⟨hAx,hxAx⟩ := mem_iUnion.mp hγ
  let q := QuotientGroup.mk' (Subgroup.center SL(2, ℝ))
  obtain ⟨A,hA,hAγ⟩ := γ.property
  obtain ⟨g,hg⟩ := (originalWordEquiv s₀).surjective ⟨A,hA⟩
  let W (s : ℝ≥0) := wordMatrix (s : ℝ) g
  have hWA : W s₀ = A := congrArg Subtype.val hg
  have hWγ : q (W s₀) = (γ : PSL2) := by rw [hWA]; exact hAγ
  have hCont : Continuous W := (wordMatrix_continuous g).comp continuous_subtype_val
  have hAx' : IsAxial (q (W s₀)) := hWγ.symm ▸ hAx
  have hxAx' : x ∈ axisSet (q (W s₀)) := by rw [hWγ]; exact hxAx
  obtain ⟨f,hf,hf₀,hF⟩ := axial_point_continuous_local_in_family hCont.continuousAt hAx' x hxAx'
  refine ⟨f,hf,hf₀,hF.mono ?_⟩
  intro s hs
  let g' : literalEffectiveCoreGroup s := ⟨q (W s),⟨W s,(originalWordEquiv s g).property,rfl⟩⟩
  exact mem_iUnion.mpr ⟨g',mem_iUnion.mpr ⟨hs.1,hs.2⟩⟩

private theorem literal_effective_core_group_eq_deck (s : ℝ≥0) :
    literalEffectiveCoreGroup s = Deck (literalSourceSurfaceGroup s) := by
  change (sourceGroup s).map (QuotientGroup.mk' (Subgroup.center SL(2,ℝ))) =
    (sourcePSLHom (sourceParameter s)).range
  rw [sourcePSLHom_range]
  rfl

/-- The literal zero-waist closed axes hull is the whole original plane.
Any omitted point would give an actual exterior of infinite area in the
same cofinite source quotient. -/
theorem literal_endpoint_core_eq_univ : coreDomain (literalEffectiveCoreGroup 0) = univ := by
  rw [literal_effective_core_group_eq_deck]
  let S := literalSourceSurfaceGroup 0
  let G := Deck S
  let l := literalSourceSurfaceSL2Lift 0
  let C := coreDomain G
  let : DiscreteTopology G := S.property.1
  let : IsCancelSMul G ℍ := WP.V5.Stage1.CoherentLift.native_free_of_torsionFree G S.property.2
  let : DiscreteTopology l.group := literalNormalSourceFamily.discrete 0
  let : IsCancelSMul l.group ℍ := literalNormalSourceFamily.free 0
  have hArea : OrbitSurface.area l.group univ ≠ ⊤ := zero_waist_source_area_ne_top
  have hCyc : ¬ IsCyclic G := fun h => hArea
    (WP.V5.Stage1.CyclicMetric.area_univ_top_of_cyclic l.group (l.equivalence.isCyclic.mpr h))
  obtain ⟨⟨o,ho⟩,hGeo,_,hBoundary⟩ :=
    WP.V5.Stage1.FGCore.original_core_geometry_of_cofinite_ambient G l hCyc hArea
  have hB : IsCompact (boundary l.group C) :=
    WP.V5.Stage1.CompactCoreBoundary.boundary_compact_of_projected_frontier l.group C
      (WP.V5.Stage1.FGCore.core_invariant G l) (coreDomain_closed G) hBoundary
  apply Set.eq_univ_of_forall
  intro x
  by_contra hx
  have h := WP.V5.Local.ConformalWitness.AnchoredHull.actual_core_exterior_component_area_eq_top
    l.group C (WP.V5.Stage1.FGCore.core_invariant G l) (coreDomain_closed G) (coreDomain_convex G)
    hGeo hB o ho x hx
  have hLe : OrbitSurface.area l.group
      (connectedComponentIn (imageDomain l.group C)ᶜ (OrbitSurface.projection l.group x)) ≤
      OrbitSurface.area l.group univ := measure_mono (subset_univ _)
  rw [h] at hLe
  exact hArea (top_le_iff.mp hLe)

end WP.V5.Spectral.SchulzeExact
