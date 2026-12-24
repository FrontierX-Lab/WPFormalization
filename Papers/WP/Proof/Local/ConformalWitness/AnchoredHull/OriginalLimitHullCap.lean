import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.OriginalSmoothHullCap
import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.ElementaryOriginalDomain
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.OriginalLimit

/-! The X.5 hull estimates on the very same limiting WP surfaces that
supply the original simple-waist finite-side theorem in X.1. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
open Set Filter MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal Topology
universe v w z

namespace WP.V5.Local.ConformalWitness.AnchoredHull

open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource WP.V5.Local.Statements WP.V5.Local.HyperbolicLaw WP.V5.Local.InvariantLaw
open WP.V5.Stage1 WP.V5.Stage1.NativeQuotient WP.V5.Stage1.CyclicMetric WP.V5.Stage1.CompactCoreBoundary
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain PrimitiveAxisBridge

/-- For the original positive-density WP limit, both hull inequalities
and the finite outer cap hold for precompact connected smooth domains and the original transverse unions. The elementary alternative also holds on the same domains. No finite-side predicate is an incoming premise. -/
theorem exists_original_wp_irs_with_x5_hull_bounds
    {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{0,v} P}
    {H : HyperbolicCurveGeometry.{0,v,w} G} (A : AmbientRealization H)
    (T : MulticurveTopology.{0,v,w,z} G H) (AC : AmbientCurveCompatibility A T)
    (SB : SourceBundle A AC.complete_domain) (W0 : ClassicalWPSource SB)
    (MI : MirzakhaniIntegration G H T) (S : ClassicalBorderedSlices W0)
    (lam : ℝ) (hlam : 0 < lam) :
    ∃ η : Measure SurfaceGroup, IsProbabilityMeasure η ∧ IsSurfaceIRS η ∧
      AnnealedAt SB quotientClassicalGeometry lam (unframedQuotientLaw quotientClassicalGeometry η) ∧
      QuenchedAt SB quotientClassicalGeometry lam (unframedQuotientLaw quotientClassicalGeometry η) ∧
      ∀ᵐ Γ ∂η, ∀ l : SL2Lift (Deck Γ),
        let _ : DiscreteTopology (Deck Γ) := Γ.property.1
        let _ := CoherentLift.native_free_of_torsionFree (Deck Γ) Γ.property.2
        let _ := CoherentLift.lift_discrete (Deck Γ) l
        let _ := CoherentLift.lift_free (Deck Γ) l
        ∀ (Ω : Set (OrbitSurface l.group)) (x : ℍ),
          IsOpen Ω → IsConnected Ω → OrbitSurface.projection l.group x ∈ Ω → IsCompact (closure Ω) →
          (HasNativeSmoothBoundary l.group Ω ∨ ∃ D K : Set (OrbitSurface l.group),
            Ω = D ∪ K ∧ IsOpen D ∧ IsOpen K ∧ IsCompact (closure D) ∧ IsCompact (closure K) ∧
            HasNativeSmoothBoundary l.group D ∧ HasNativeSmoothBoundary l.group K ∧
            NativeBoundariesTransverse l.group D K) →
          let GΩ := originalDomainPSLGroup (Deck Γ) l Ω x
          let Y := OrbitSurface.projection l.group '' CoreCover.coreDomain GΩ
          let P := (Measure.hausdorffMeasure 1 : Measure (OrbitSurface l.group))
          (IsCyclic GΩ → OrbitSurface.area l.group Ω ≤ P (frontier Ω)) ∧
          (¬ IsCyclic GΩ →
            OrbitSurface.area l.group (Ω \ Y) ≤ P (frontier Ω) ∧
            P (frontier Y) ≤ P (frontier Ω) ∧
            ∃ c : Classes.Primitive l.group, ∃ p ∈ interior Y, p ∉ Classes.trace l.group c ∧
              let C := closure (connectedComponentIn (Classes.trace l.group c)ᶜ p)
              OrbitSurface.area l.group C ≠ ⊤ ∧ Y ⊆ C ∧ frontier C = Classes.trace l.group c ∧
              (P (frontier C)).toReal ≤ (P (frontier Ω)).toReal ∧
              (OrbitSurface.area l.group Ω).toReal - (P (frontier Ω)).toReal ≤
                (OrbitSurface.area l.group C).toReal) := by
  obtain ⟨η,hProb,hIRS,hA,hQ,hGeo⟩ :=
    exists_original_wp_irs_with_unique_finite_waist_sides A T AC SB W0 MI S lam hlam
  refine ⟨η,hProb,hIRS,hA,hQ,?_⟩
  filter_upwards [hGeo] with Γ hΓ
  intro l _ _ _ _ Ω x hOpen hConn hx hCompact hRegular GΩ Y P
  let : LocallyPathConnectedSpace ℍ := Axial.CyclicCoordinates.planeCoordinates.symm.locallyPathConnectedSpace
  let : LocallyPathConnectedSpace (OrbitSurface l.group) :=
    (OrbitSurface.isOpenQuotientMap_projection l.group).isQuotientMap.locallyPathConnectedSpace
  let : PathConnectedSpace Ω := isPathConnected_iff_pathConnectedSpace.mp
    (hOpen.isConnected_iff_isPathConnected.mp hConn)
  have hAreaInf : OrbitSurface.area l.group univ = ⊤ := by
    have hMP := liftForward_measurePreserving Γ l
    have hA := hMP.measure_preimage (s := univ) MeasurableSet.univ.nullMeasurableSet
    simpa only [preimage_univ,hΓ.2.1] using hA
  have hY := original_projected_axes_hull_eq (Deck Γ) l Ω x
  have hFinite : OrbitSurface.area l.group Ω ≠ ⊤ :=
    ((measure_mono subset_closure).trans_lt hCompact.measure_lt_top).ne
  have hSides (c : Classes.Primitive l.group)
      (hSimple : InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group c).axis)
        (Ico 0 (Classes.length l.group c))) :
      ∃ z ∉ Classes.trace l.group c,
        OrbitSurface.area l.group (connectedComponentIn (Classes.trace l.group c)ᶜ z) ≠ ⊤ := by
    obtain ⟨U,⟨hFin,z,hz,hU⟩,_⟩ := hΓ.2.2 l c hSimple
    exact ⟨z,hz,hU ▸ hFin⟩
  have hBoundary :
      (∀ q ∈ frontier Ω, ∀ V₀ ∈ 𝓝 q, ∃ V ∈ 𝓝 q, V ⊆ V₀ ∧ IsPreconnected (Ω ∩ V)) ∧
      (∀ K : Set ℍ, IsCompact K → (Measure.hausdorffMeasure 1 : Measure ℍ)
        (frontier (OrbitSurface.projection l.group ⁻¹' Ω) ∩ K) < ⊤) := by
    rcases hRegular with hSmooth | ⟨D,K,hUnion,hD,hK,_,_,hDSmooth,hKSmooth,hCross⟩
    · exact ⟨actual_smooth_domain_preconnected_boundary_slices l.group Ω hSmooth,
        actual_smooth_domain_upstairs_frontier_locally_finite l.group Ω hSmooth⟩
    · rw [hUnion]
      exact ⟨actual_transverse_domain_union_preconnected_boundary_slices l.group D K
          hD hK hDSmooth hKSmooth hCross,
        actual_smooth_domain_union_upstairs_frontier_locally_finite l.group D K hDSmooth hKSmooth⟩
  constructor
  · intro hCyclic
    let _ := hCyclic
    let e := (originalDomainCoherentLift (Deck Γ) l Ω x).equivalence
    have hElem : IsCyclic (componentGroup l.group Ω x) :=
      isCyclic_of_injective e.toMonoidHom e.injective
    exact actual_original_elementary_area_le_frontier l.group Ω x hOpen hx
      hBoundary.1 hFinite hBoundary.2 hElem
  · intro hNoncyclic
    have hFg := originalDomainPSLGroup_fg (Deck Γ) l Ω x hOpen hx hCompact hBoundary.1
    have hExterior := actual_original_axes_hull_exterior_area_le_frontier (Deck Γ) l Ω x
      hOpen hx hBoundary.1 hFinite hBoundary.2 hFg hNoncyclic
    refine ⟨by simpa only [Y,hY] using hExterior,?_⟩
    rcases hRegular with hSmooth | ⟨D,K,hUnion,hD,hK,hDC,hKC,hDSmooth,hKSmooth,hCross⟩
    · have hCap := actual_original_smooth_hull_cap_bounds (Deck Γ) l Ω x hAreaInf
        hOpen hx hCompact hSmooth hNoncyclic (fun c _ _ hSimple => hSides c hSimple)
      simpa only [Y,hY] using hCap
    · obtain ⟨hp,c,_,hCap⟩ :=
        actual_original_transverse_union_hull_cap_bounds_of_finite_sides (Deck Γ) l Ω x D K hUnion
          hAreaInf hD hK hx hDC hKC hDSmooth hKSmooth hCross hNoncyclic
          (fun c _ _ hSimple => hSides c hSimple)
      refine ⟨?_,c,?_⟩
      · simpa only [Y,GΩ,hY] using hp
      · simpa only [Y,GΩ,hY] using hCap


end WP.V5.Local.ConformalWitness.AnchoredHull
