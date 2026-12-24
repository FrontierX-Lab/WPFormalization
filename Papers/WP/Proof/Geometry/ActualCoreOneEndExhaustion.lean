import Papers.WP.Proof.Geometry.CofinalConnectedClosedTail
import Papers.WP.Proof.Geometry.ActualCoreClosedFunnel
import Papers.WP.Proof.Geometry.ActualClosedCuspCylinders
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualOneFunnelAnnuli

/-! The exact single ordinary cusp or funnel gives a cofinal connected
exhaustion exterior on the same complete original quotient. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false

open scoped UpperHalfPlane MatrixGroups Topology
open Set

namespace WP.Geometry.HyperbolicModel.ConvexDomain

open Axial Axial.Classification PrimitiveAxisBridge
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.V5.Stage1.CoreDoubleSeam WP.V5.Stage1.CompactCoreBoundary
open WP.V5.Spectral.SchulzeExact

/-- One actual end is enough to put every compact set inside a compact
truncation having connected exterior. Both kinds of actual end are handled
by their original closed-cylinder charts. -/
theorem actual_core_one_end_cofinal_preconnected_complement
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (C : Set ℍ) (hInv : Invariant Γ C) (hc : IsClosed C) (hconv : GeodesicallyConvex C)
    (hgeo : LocallyGeodesicBoundary C) (o : ℍ) (ho : o ∈ interior C)
    (hB : IsCompact (boundary Γ C)) (hArea : OrbitSurface.area Γ (imageDomain Γ C) ≠ ⊤)
    (hOne : Nat.card (ParabolicCuspClass Γ) + Nat.card (ConnectedComponents (boundary Γ C)) = 1)
    (K : Set (OrbitSurface Γ)) (hK : IsCompact K) :
    ∃ L : Set (OrbitSurface Γ), IsCompact L ∧ K ⊆ L ∧ IsPreconnected Lᶜ := by
  obtain ⟨ε, hε, hεq, hTrim, hFinite, _⟩ :=
    finite_area_convex_core_parabolic_truncation Γ C hInv hc hconv hgeo o ho hB hArea
  let : Finite (ParabolicCuspClass Γ) := hFinite
  let : Finite (ConnectedComponents (boundary Γ C)) :=
    finite_boundary_components_of_boundaryCompact Γ C hInv hc hgeo hB
  by_cases hCusp : Nat.card (ParabolicCuspClass Γ) = 0
  · have hBoundary : Nat.card (ConnectedComponents (boundary Γ C)) = 1 := by omega
    have hThin : parabolicThinPart Γ ε = ∅ := by
      let : IsEmpty (ParabolicCuspClass Γ) :=
        ⟨fun d => (show 0 < Nat.card (ParabolicCuspClass Γ) from
          Nat.card_pos_iff.mpr ⟨⟨d⟩, hFinite⟩).ne' hCusp⟩
      rw [parabolicThinPart_eq_cuspClassRegions, iUnion_of_empty]
    have hCore : IsCompact (imageDomain Γ C) := by simpa only [hThin, sdiff_empty] using hTrim
    have hN : Nonempty (ConnectedComponents (boundary Γ C)) :=
      (Nat.card_eq_one_iff_unique.mp hBoundary).2
    obtain ⟨z⟩ := ConnectedComponents.nonempty_iff_nonempty.mp hN
    obtain ⟨w, _⟩ := (boundaryProjection_openQuotient Γ C hInv hc).surjective z
    obtain ⟨P, _, hP⟩ := normalized_complete_boundary C hgeo w.val w.property
    let i : BoundaryWall C := ⟨range (conjugateAxis P), P, rfl, hP⟩
    obtain ⟨u, hu⟩ := exists_boundary_primitiveAxis_of_boundaryCompact Γ C hInv hc hgeo hB P hP
    obtain ⟨hd, E, _⟩ :=
      actual_wallOutside_closed_cylinder C o ho Γ hInv hc hconv hgeo i u (congrArg range hu)
    let d : SL(2, ℝ) := ((deckEquiv Γ).symm u.deck : Γ)
    let J := OrbitSurface.projection Γ '' closure (wallOutside C o ho i)
    have hJ : IsClosed J := projected_closed_wallOutside_isClosed Γ C hInv hconv o ho hc hgeo i
    have hCover : imageDomain Γ C ∪ J = univ := by
      apply eq_univ_of_forall
      intro p
      by_cases hp : p ∈ imageDomain Γ C
      · exact Or.inl hp
      · apply Or.inr
        have he := image_wallOutside_eq_of_single_core_boundary Γ C hInv hc hconv hgeo o ho
          hBoundary i
        exact image_mono subset_closure (he.symm ▸ hp)
    let : Fact (0 < translationLength d) := ⟨translationLength_pos d hd⟩
    exact closed_tail_cofinal_preconnected_complement J (imageDomain Γ C) hJ hCore hCover E K hK
  · have hCuspOne : Nat.card (ParabolicCuspClass Γ) = 1 := by omega
    have hBoundary : Nat.card (ConnectedComponents (boundary Γ C)) = 0 := by omega
    have hEmpty : boundary Γ C = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro z hz
      have hN : Nonempty (ConnectedComponents (boundary Γ C)) :=
        ConnectedComponents.nonempty_iff_nonempty.mpr ⟨⟨z, hz⟩⟩
      exact (Nat.card_pos_iff.mpr ⟨hN, inferInstance⟩).ne' hBoundary
    have hC : C = univ := (wallEmptyBoundary Γ C o ho hInv hc hconv hgeo hEmpty).1
    have hImage : imageDomain Γ C = univ := by
      unfold imageDomain
      rw [hC, image_univ]
      exact (OrbitSurface.projection_surjective Γ).range_eq
    let : Subsingleton (ParabolicCuspClass Γ) := (Nat.card_eq_one_iff_unique.mp hCuspOne).1
    obtain ⟨c⟩ := (Nat.card_eq_one_iff_unique.mp hCuspOne).2
    have hThin : parabolicThinPart Γ ε = cuspClassRegionAt Γ ε c := by
      rw [parabolicThinPart_eq_cuspClassRegions]
      ext p
      rw [mem_iUnion]
      exact ⟨fun ⟨j, hj⟩ => (Subsingleton.elim j c) ▸ hj, fun hp => ⟨c, hp⟩⟩
    let U := cuspClassRegionAt Γ ε c
    let J := closure U
    have hCore : IsCompact Uᶜ := by simpa only [hThin, hImage, compl_eq_univ_sdiff] using hTrim
    have hCover : Uᶜ ∪ J = univ := by
      apply eq_univ_of_forall
      intro p
      by_cases hp : p ∈ U
      · exact Or.inr (subset_closure hp)
      · exact Or.inl hp
    let q := cuspClassShift Γ c
    let : CompactSpace (AddCircle q) :=
      compactSpace_addCircle_of_ne_zero q (cuspClassShift_ne_zero Γ c)
    exact closed_tail_cofinal_preconnected_complement J Uᶜ isClosed_closure hCore hCover
      (actualClosedCuspCylinder Γ ε hε hεq c) K hK

end WP.Geometry.HyperbolicModel.ConvexDomain
