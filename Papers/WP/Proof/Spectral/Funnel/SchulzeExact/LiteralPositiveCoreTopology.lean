import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.LiteralCanonicalCusps
import Papers.WP.Proof.Spectral.Funnel.LongWaist
import Papers.WP.Proof.Spectral.Funnel.NativePantsTopology.ActualCorePantsTopology
import Papers.WP.Proof.Local.RankTwo.ActualCoreTopology
import Papers.WP.Proof.Geometry.ActualCoreDoubleSeam.ConvexCoreTruncation
import Papers.WP.Proof.Spectral.OperatorFormCore.DiscreteSpectrumBelowEssential
import Papers.WP.Proof.Spectral.OperatorFormCore.NonnegativeSpectrum
import Papers.WP.Proof.Spectral.OriginalRayleigh.Constant
import Papers.WP.Proof.Spectral.V5FiniteAreaSpectralStatements

/-! The core of the literal positive-waist quotient has two actual cusps
and one actual geodesic boundary. Its topology comes from the original
free generating pair and the nonzero actual spectral bottom. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory
open scoped MatrixGroups UpperHalfPlane Topology ENNReal

namespace WP.V5.Spectral.SchulzeExact

open WP.V5.Local WP.V5.Local.Representation WP.V5.Stage1
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next PartialSpectral
open WP.V5.Spectral.FunnelPingPongProof WP.V5.Spectral.FunnelEnergyProof
open WP.V5.Spectral.FunnelLongWaist WP.V5.Spectral.FunnelWaistBorel
open WP.V5.Spectral.HeckeIndexTwoProof WP.V5.Stage1.FunnelSmoothFamily
open WP.Geometry.HyperbolicModel ConvexDomain WP.Geometry.HyperbolicCusps

/-- Positive actual spectral bottom excludes finite area on the full
literal surface. The uncut finite-area zero mode would be nonzero. -/
theorem literal_positive_full_area_eq_top (s : Waist) :
    let := literalFunnelFamily.discrete s
    let := literalFunnelFamily.free s
    OrbitSurface.area (actualFunnelGroup s) univ = ⊤ := by
  let Γ := actualFunnelGroup s
  let : DiscreteTopology Γ := literalFunnelFamily.discrete s
  let : IsCancelSMul Γ ℍ := literalFunnelFamily.free s
  let hG := literalFunnelFamily.graph s
  let A := ActualOperator.laplacian Γ hG
  by_contra hArea
  let : IsFiniteMeasure (ActualPDE.surfaceArea Γ) := ⟨lt_top_iff_ne_top.mpr hArea⟩
  have hEigen : IsEigenvalue A 0 := by
    intro h
    have hMem : ActualOperator.oneL2 Γ ∈ eigenspace A 0 := by
      rw [ActualOperator.zero_eigenspace_eq_constants Γ hG]
      exact Submodule.subset_span (Set.mem_singleton _)
    rw [h, Submodule.mem_bot] at hMem
    exact WP.V5.Spectral.OriginalRayleigh.source_oneL2_ne_zero Γ hMem
  have hPos : BddBelow (realSpectrum A) := ⟨0, fun _ ht =>
    WP.V5.Spectral.OperatorFormCore.nonnegative_selfAdjoint_realSpectrum_subset A
      (ActualOperator.laplacian_selfAdjoint Γ hG) (ActualOperator.laplacian_isClosed Γ hG)
      (ActualOperator.actual_laplacian_nonnegative Γ hG) ht⟩
  have hLe : actualFunnelEnergy literalFunnelFamily s ≤ 0 :=
    csInf_le hPos (isEigenvalue_mem_realSpectrum A hEigen)
  exact (not_lt_of_ge hLe) (actual_funnel_energy_bounds literalFunnelFamily s).1

private theorem literal_pair_generates (s : Waist) :
    let Λ := sourceParabolicAtWaist s.val s.property
    let e := (wordEquiv s).trans (literalWaistLift s).equivalence
    Subgroup.closure ({e (FreeGroup.of true), e (FreeGroup.of false)} : Set (Deck Λ)) = ⊤ := by
  dsimp only
  let Λ := sourceParabolicAtWaist s.val s.property
  let e := (wordEquiv s).trans (literalWaistLift s).equivalence
  let a := e (FreeGroup.of true)
  let b := e (FreeGroup.of false)
  have hS : e.toMonoidHom '' Set.range (FreeGroup.of : Bool → FreeGroup Bool) = {a, b} := by
    ext x
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      cases i <;> simp [a, b]
    · intro hx
      rcases Set.mem_insert_iff.mp hx with rfl | hx
      · exact ⟨_, ⟨true, rfl⟩, rfl⟩
      · rw [Set.mem_singleton_iff] at hx
        subst x
        exact ⟨_, ⟨false, rfl⟩, rfl⟩
  rw [← hS, ← MonoidHom.map_closure, FreeGroup.closure_range_of, Subgroup.map_top]
  exact MonoidHom.range_eq_top.mpr e.surjective

/-- The actual positive-waist convex core has negative Euler characteristic
one, two genuine parabolic cusp classes and one genuine boundary circle. -/
theorem literal_positive_core_exact_topological_type (s : Waist) :
    let Λ := sourceParabolicAtWaist s.val s.property
    let Γ := actualFunnelGroup s
    let l := literalWaistLift s
    let C := CoreCover.coreDomain (Deck Λ)
    let : IsCancelSMul (Deck Λ) ℍ := parabolicSurfaceGroup_free _ (source_waist_parameter_gt_two s.val s.property)
    let : DiscreteTopology Γ := CoherentLift.lift_discrete (Deck Λ) l
    let : IsCancelSMul Γ ℍ := CoherentLift.lift_free (Deck Λ) l
    let B := CoreDoubleSeam.coreBorderedGeometry (Deck Λ) l
      (sourceParabolicAtWaist_fg s.val s.property) (sourceParabolicAtWaist_noncyclic s.val s.property)
    B.negativeEuler = 1 ∧ B.genus = 0 ∧ B.cusps = 2 ∧ B.boundaries = 1 ∧
      Nat.card (ParabolicCuspClass Γ) = 2 ∧ Nat.card (ConnectedComponents (boundary Γ C)) = 1 := by
  dsimp only
  let Λ := sourceParabolicAtWaist s.val s.property
  let Γ := actualFunnelGroup s
  let l := literalWaistLift s
  let C := CoreCover.coreDomain (Deck Λ)
  let : IsCancelSMul (Deck Λ) ℍ := parabolicSurfaceGroup_free _ (source_waist_parameter_gt_two s.val s.property)
  let : DiscreteTopology Γ := CoherentLift.lift_discrete (Deck Λ) l
  let : IsCancelSMul Γ ℍ := CoherentLift.lift_free (Deck Λ) l
  let hfg := sourceParabolicAtWaist_fg s.val s.property
  let hnc := sourceParabolicAtWaist_noncyclic s.val s.property
  let B := CoreDoubleSeam.coreBorderedGeometry (Deck Λ) l hfg hnc
  let e := (wordEquiv s).trans l.equivalence
  let a := e (FreeGroup.of true)
  let b := e (FreeGroup.of false)
  have hGen : Subgroup.closure ({a, b} : Set (Deck Λ)) = ⊤ := literal_pair_generates s
  have hComm : ¬Commute a b := by
    intro h
    apply free_bool_generators_not_commute
    apply e.injective
    simpa only [map_mul] using h.eq
  obtain ⟨_, hEuler, hCusp, hBound, hType⟩ :=
    WP.V5.Local.RankTwo.two_generated_actual_core_topological_type Λ l a b hGen hComm
  change B.negativeEuler = 1 at hEuler
  change B.cusps = Nat.card (ParabolicCuspClass Γ) at hCusp
  change B.boundaries = Nat.card (ConnectedComponents (boundary Γ C)) at hBound
  change (B.genus = 0 ∧ B.cusps + B.boundaries = 3) ∨
    (B.genus = 1 ∧ B.cusps + B.boundaries = 1) at hType
  have hGeo := StrongFGCore.Classical.finitelyGenerated_core_geometry (Deck Λ) l hfg hnc
  let o := hGeo.1.choose
  let ho := hGeo.1.choose_spec
  let hInv := FGCore.core_invariant (Deck Λ) l
  let hClosed := CoreCover.coreDomain_closed (Deck Λ)
  let hConv := CoreCover.coreDomain_convex (Deck Λ)
  let hB := CompactCoreBoundary.core_boundary_compact (Deck Λ) l hfg hnc
  obtain ⟨_, _, _, _, hFiniteCusps, _⟩ :=
    CoreDoubleSeam.finite_area_convex_core_parabolic_truncation Γ C hInv hClosed hConv
      hGeo.2.1 o ho hB hGeo.2.2.1
  let : Finite (ParabolicCuspClass Γ) := hFiniteCusps
  let w := 2 * Real.cosh (s.val / 4)
  let hw := source_waist_parameter_gt_two s.val s.property
  let cA : ParabolicCuspClass Γ := originalACusp w hw
  let cB : ParabolicCuspClass Γ := Quotient.mk _ ⟨originalBElement w, originalB_primitive_parabolic w hw⟩
  have hAB : cA ≠ cB := literal_canonical_parabolic_cusps_distinct s
  have hCuspLower : 2 ≤ B.cusps := by
    rw [hCusp]
    let f : Bool → ParabolicCuspClass Γ := fun i => if i then cA else cB
    have hF : Function.Injective f := by
      intro i j h
      cases i <;> cases j <;> simp [f, hAB, hAB.symm] at *
    simpa using Nat.card_le_card_of_injective f hF
  have hFr : (frontier C).Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro hEmpty
    let : PathConnectedSpace ℍ := Axial.CyclicCoordinates.planeCoordinates.symm.pathConnectedSpace
    have hWhole : C = univ :=
      (isClopen_iff_frontier_eq_empty.mpr hEmpty).eq_univ (hGeo.1.mono interior_subset)
    have hArea : OrbitSurface.area Γ (imageDomain Γ C) = ⊤ := by
      rw [hWhole, imageDomain, Set.image_univ, (OrbitSurface.projection_surjective Γ).range_eq]
      exact literal_positive_full_area_eq_top s
    exact hGeo.2.2.1 hArea
  have hBoundLower : 1 ≤ B.boundaries := by
    rw [hBound]
    let : Finite (ConnectedComponents (boundary Γ C)) :=
      CompactCoreBoundary.finite_boundary_components_of_boundaryCompact Γ C hInv hClosed hGeo.2.1 hB
    obtain ⟨x, hx⟩ := hFr
    let y : frontier (imageDomain Γ C) := ⟨OrbitSurface.projection Γ x, by
      rw [← CompactCoreBoundary.projected_frontier_eq Γ C hInv]
      exact mem_image_of_mem _ hx⟩
    let z := (boundaryAmbientHomeomorph Γ C hInv hClosed).symm y
    let : Nonempty (ConnectedComponents (boundary Γ C)) := ⟨ConnectedComponents.mk z⟩
    exact Nat.card_pos
  have hGenus : B.genus = 0 := by rcases hType with h | h <;> omega
  have hCuspExact : B.cusps = 2 := by rcases hType with h | h <;> omega
  have hBoundExact : B.boundaries = 1 := by rcases hType with h | h <;> omega
  exact ⟨hEuler, hGenus, hCuspExact, hBoundExact, hCusp.symm.trans hCuspExact,
    hBound.symm.trans hBoundExact⟩

end WP.V5.Spectral.SchulzeExact
