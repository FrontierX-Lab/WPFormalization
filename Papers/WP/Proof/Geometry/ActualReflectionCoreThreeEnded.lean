import Papers.WP.Proof.Geometry.ActualPantsReflectionCore
import Papers.WP.Proof.Geometry.ActualCoreOneEndExhaustion

/-! Separated escaping regions determine the genus-zero alternative for the
same rank-two convex core. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false

open scoped UpperHalfPlane MatrixGroups Topology
open Set

namespace WP.V5.Local.BorderedSource

open WP.V5.Local WP.V5.Local.Joint WP.V5.Stage1.CompactCoreBoundary
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicCusps

/-- The rank-two original deck has a genuine genus-zero core once its
actual quotient supplies the three separated escaping regions. -/
theorem effectiveReflectionDeck_genus_zero_of_separated_ends
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (f : FreeGroup Bool ≃* Γ)
    (U : Fin 3 → Set (OrbitSurface Γ)) (hOpen : ∀ i, IsOpen (U i))
    (hDis : Pairwise fun i j => Disjoint (U i) (U j))
    (hCompact : IsCompact (⋃ i, U i)ᶜ)
    (hEscape : ∀ (i : Fin 3) (K : Set (OrbitSurface Γ)), IsCompact K →
      ∃ p ∈ U i, p ∉ K) :
    let G := effectiveReflectionDeck Γ
    ∃ B : WP.External.HyperbolicPacking.BorderedGeometry.{0, 0},
      B.surface.domain = CoreCover.coreDomain G ∧ B.surface.Γ = PrimitiveAxisBridge.DeckGroup Γ ∧
      B.negativeEuler = 1 ∧ B.surface.area univ = ENNReal.ofReal (2 * Real.pi) ∧
      B.cusps = Nat.card (ParabolicCuspClass Γ) ∧
      B.boundaries =
        Nat.card (ConnectedComponents (boundary Γ (CoreCover.coreDomain G))) ∧
      B.genus = 0 ∧ B.cusps + B.boundaries = 3 := by
  let G := effectiveReflectionDeck Γ
  let : DiscreteTopology G := effectiveReflectionDeck_discrete Γ
  let : IsCancelSMul G ℍ := effectiveReflectionDeck_free Γ
  let l := effectiveReflectionDeck_lift Γ
  let C := CoreCover.coreDomain G
  obtain ⟨B, hDom, hGrp, hEuler, hArea, hCusp, hBoundary, hType⟩ :=
    effectiveReflectionDeck_bordered_geometry Γ f
  refine ⟨B, hDom, hGrp, hEuler, hArea, hCusp, hBoundary, ?_⟩
  rcases hType with h | h
  · exact h
  · rw [hCusp, hBoundary] at h
    obtain ⟨⟨o, ho⟩, hGeo, hCoreArea, hFrontier⟩ :=
      effectiveReflectionDeck_core_geometry Γ f
    have hInv : Invariant Γ C := WP.V5.Stage1.FGCore.core_invariant G l
    have hClosed : IsClosed C := CoreCover.coreDomain_closed G
    have hConv : GeodesicallyConvex C := CoreCover.coreDomain_convex G
    have hB := boundary_compact_of_projected_frontier Γ C hInv hClosed hFrontier
    have hOne := actual_core_one_end_cofinal_preconnected_complement Γ C hInv hClosed hConv
      hGeo o ho hB hCoreArea h.2
    exact (not_separated_divergence_of_cofinal_preconnected_complement
      U hOpen hDis hCompact hEscape hOne).elim

end WP.V5.Local.BorderedSource
