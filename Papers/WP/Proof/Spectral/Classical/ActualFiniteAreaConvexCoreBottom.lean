import Papers.WP.Proof.Spectral.Classical.ActualFunnelCatalogue
import Papers.WP.Proof.Spectral.Classical.ActualCuspHeightTruncation
import Papers.WP.Proof.Geometry.ActualCoreDoubleSeam.ConvexCoreTruncation
import Papers.WP.Proof.Geometry.CanonicalUnitCuspTrimming

/-! Sharp subquarter bottom eigenvalue existence on the original complete
quotient under finite-area convex-core geometry. -/

noncomputable section
set_option autoImplicit false

open Set Function
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Spectral.Classical

open WP.V5.Task2.CriticalMoving WP.V5.Stage1.CoreDoubleSeam
open WP.Geometry.HyperbolicModel ConvexDomain PrimitiveAxisBridge
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis Axial.AxisClassification

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- The whole complete quotient may have infinite area. A finite-area convex
core with compact geodesic boundary suffices for the actual spectral conclusion. -/
theorem actual_bottom_isEigenvalue_of_finite_area_convex_core
    (C : Set ℍ) (hInv : Invariant Γ C) (hc : IsClosed C) (hconv : GeodesicallyConvex C)
    (hgeo : LocallyGeodesicBoundary C) (o : ℍ) (ho : o ∈ interior C)
    (hB : IsCompact (boundary Γ C)) (hArea : OrbitSurface.area Γ (imageDomain Γ C) ≠ ⊤)
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))
    (hBottom : sInf (PartialSpectral.realSpectrum (ActualOperator.laplacian Γ hG)) < 1 / 4) :
    PartialSpectral.IsEigenvalue (ActualOperator.laplacian Γ hG)
      (sInf (PartialSpectral.realSpectrum (ActualOperator.laplacian Γ hG))) := by
  classical
  obtain ⟨ε, hε, _, hCoreTrunc, hFiniteCusp, hInside⟩ :=
    finite_area_convex_core_parabolic_truncation Γ C hInv hc hconv hgeo o ho hB hArea
  let X := ParabolicCuspClass Γ
  let : Finite X := hFiniteCusp
  let : Fintype X := Fintype.ofFinite X
  obtain ⟨g, P, hg, hFrame, _, hCuspDisjoint, _⟩ := actual_complete_unit_cusp_charts Γ
  obtain ⟨a, ha, hCuspInside, hTrunc⟩ :=
    exists_actual_cuspHeight_truncation Γ C hc hInv ε hε hCoreTrunc hInside g P hg hFrame
  obtain ⟨hFiniteWalls, γ, hγ, hPrim, hAxis, hSide, hFunnelDisjoint, hCover⟩ :=
    actual_outward_funnel_catalogue Γ C hInv hc hconv hgeo o ho hB
  let Y := BoundaryPrimitiveClass Γ C
  let : Finite Y := hFiniteWalls
  let : Fintype Y := Fintype.ofFinite Y
  let U (c : X) := actualUnitCuspHeightRegion Γ (P c) (Ioi a)
  let V (c : X) := actualUnitCuspHeightRegion Γ (P c) (Ioi (2 * a))
  let F (j : Y) := actualOutwardFunnelRegion Γ (γ j) (hγ j)
  have hSmall (c : X) : U c ⊆ OrbitSurface.projection Γ ''
      ((fun z : ℍ => P c • z) '' horoballStrip 1 1) := by
    rw [← actualUnitCuspHeightRegion_Ioi Γ (P c) 1 zero_lt_one]
    exact image_mono (prod_mono_right (Ioi_subset_Ioi ha))
  have hCross (c : X) (j : Y) : Disjoint (U c) (F j) := by
    rw [Set.disjoint_left]
    intro q hq hF
    have hOut : q ∈ (imageDomain Γ C)ᶜ := hCover ▸ mem_iUnion.mpr ⟨j, hF⟩
    exact hOut (interior_subset (hCuspInside c hq))
  have hDisjoint : Pairwise (Disjoint on (Sum.elim U F : X ⊕ Y → Set (ActualPDE.Surface Γ))) := by
    intro i j hne
    cases i with
    | inl i =>
        cases j with
        | inl j =>
            exact (hCuspDisjoint (fun he => hne (congrArg Sum.inl he))).mono (hSmall i) (hSmall j)
        | inr j => exact hCross i j
    | inr i =>
        cases j with
        | inl j => exact (hCross j i).symm
        | inr j => exact hFunnelDisjoint (fun he => hne (congrArg Sum.inr he))
  have hCompact : IsCompact (⋃ d : X ⊕ Y, Sum.elim V F d)ᶜ := by
    rw [iUnion_sum]
    change IsCompact ((⋃ c, V c) ∪ ⋃ j, F j)ᶜ
    rw [hCover, compl_union, compl_compl, inter_comm, ← sdiff_eq]
    exact hTrunc
  exact actual_bottom_isEigenvalue_of_cusp_funnel_decomposition Γ a ha P (fun c => (g c).val)
    (fun c => (g c).property) hFrame C hc hconv hgeo hInv o ho γ hγ hPrim hAxis hSide
    hDisjoint hCompact hG hBottom

end WP.V5.Spectral.Classical
