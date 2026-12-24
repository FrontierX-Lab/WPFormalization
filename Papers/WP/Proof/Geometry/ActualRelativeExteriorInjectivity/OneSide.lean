import Papers.WP.Proof.Geometry.ActualRelativeExteriorInjectivity.OpenAnnulus
import Papers.WP.Proof.Geometry.ActualRelativeExteriorInjectivity.ActualCharts

noncomputable section
open scoped UpperHalfPlane MatrixGroups Topology
namespace WP.V5.Stage1.CollarInjectivity
open Set WP.Geometry.HyperbolicModel WP.V5.Stage1.SupportRelativeCandidate
open WP.External.ShortComplementaryRegionGeometry

/-- OWN one-exterior-side conclusion on the SAME actual convex-quotient
carrier. The full open annulus is genuinely constructed first, and its
openness follows from the plane input through actual full-quotient charts.
Regular closedness then excludes two disjoint exterior regions at one
attaching circle. No outside-index injectivity is a premise or source field. -/
theorem core_relative_regions_cannot_share_attachment
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (C : Set ℍ)
    {U V W A : Set (ConvexDomain.Space Γ C)} (hU : closure (interior U) = U)
    (hVU : V ⊆ Uᶜ) (hWU : W ⊆ Uᶜ) (hAU : A ⊆ frontier U) (hd : Disjoint V W)
    {b d : ℕ} {B : Fin b → Set (ConvexDomain.Space Γ C)}
    {D : Fin d → Set (ConvexDomain.Space Γ C)}
    (hV : RelativeDisk V A ∨ (∃ j, RelativeBoundaryAnnulus V A (B j)) ∨ RelativeCusp V A)
    (hW : RelativeDisk W A ∨ (∃ j, RelativeBoundaryAnnulus W A (D j)) ∨ RelativeCusp W A) : False := by
  obtain ⟨f, hfi, havoid, z, hz⟩ := two_regions_open_annulus hU hVU hWU hAU hd hV hW
  have ho : IsOpen (range f) := by
    simpa only [image_univ] using (annulus_into_core_isOpenMap Γ C f hfi) univ isOpen_univ
  have hsub : range f ⊆ Uᶜ := by
    have h := interior_mono havoid
    rwa [ho.interior_eq, interior_compl, hU] at h
  exact hsub (mem_range_self (z, 0)) hz

end WP.V5.Stage1.CollarInjectivity
