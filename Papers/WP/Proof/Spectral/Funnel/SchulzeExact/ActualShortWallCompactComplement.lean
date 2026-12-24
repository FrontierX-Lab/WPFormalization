import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualShortWallCuspRegions

/-! The full measured waist end and the original quarter cusp caps leave
a compact part of the actual surface. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped MatrixGroups UpperHalfPlane Topology

namespace WP.V5.Spectral.SchulzeExact

open WP.Geometry.HyperbolicModel ConvexDomain Axial Classification
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicCompactCore
open WP.V5.Stage1.CoreDoubleSeam

/-- The interior end complement is compact in the actual uncut quotient.
It has no boundary end beyond the full measured waist and the true cusps. -/
theorem actual_extended_waist_and_cusp_complement_compact
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (C : Set ℍ) (hInv : Invariant Γ C) (hc : IsClosed C) (hconv : GeodesicallyConvex C)
    (hgeo : LocallyGeodesicBoundary C) (o : ℍ) (ho : o ∈ interior C)
    (hOne : Nat.card (ConnectedComponents (boundary Γ C)) = 1)
    (hB : IsCompact (boundary Γ C)) (hArea : OrbitSurface.area Γ (imageDomain Γ C) ≠ ⊤)
    (γ : Γ) (i : BoundaryWall C) (e : ℝ) :
    IsCompact ((OrbitSurface.projection Γ '' (wallOutside C o ho i ∪ displacementRegion γ e)) ∪
      parabolicThinPart Γ (1 / 4))ᶜ := by
  obtain ⟨ε,_,hε,hCompact,_,_⟩ :=
    finite_area_convex_core_parabolic_truncation Γ C hInv hc hconv hgeo o ho hB hArea
  let V := wallOutside C o ho i ∪ displacementRegion γ e
  let U := (OrbitSurface.projection Γ '' V) ∪ parabolicThinPart Γ (1 / 4)
  have hOpen : IsOpen U := ((OrbitSurface.isOpenQuotientMap_projection Γ).isOpenMap V
    ((isOpen_wallOutside C o ho i).union (isOpen_displacementRegion γ e))).union
      (isOpen_parabolicThinPart Γ (1 / 4))
  have hExterior :=
    image_wallOutside_eq_of_single_core_boundary Γ C hInv hc hconv hgeo o ho hOne i
  apply hCompact.of_isClosed_subset hOpen.isClosed_compl
  intro p hp
  have hpC : p ∈ imageDomain Γ C := by
    by_contra h
    have hOut : p ∈ OrbitSurface.projection Γ '' wallOutside C o ho i := hExterior.symm ▸ h
    exact hp (Or.inl (image_mono subset_union_left hOut))
  refine ⟨hpC,?_⟩
  rintro ⟨z,hz,β,hβ,hTrace,hMove⟩
  exact hp (Or.inr ⟨z,hz,β,hβ,hTrace,hMove.trans
    (mul_lt_mul_of_pos_left hε (by norm_num))⟩)

end WP.V5.Spectral.SchulzeExact
