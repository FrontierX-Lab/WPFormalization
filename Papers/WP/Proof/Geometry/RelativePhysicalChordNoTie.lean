import Papers.WP.Proof.Geometry.RelativeClosureSideGeometry

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups Topology
open Set Metric

namespace WP.Geometry.HyperbolicModel.ConvexDomain

open Axial WP.Geometry.HyperbolicDirichlet WP.Geometry.HyperbolicGaussBonnet
open WP.Geometry.FiniteHalfspaces WP.Geometry.PlanarFaces

/-- A real physical point on an open genuine chord has no nonunit tie. The two sites
lie on the SAME actual C side; ideal endpoints are treated only in the genuine closure. -/
theorem physical_no_tie_on_true_closed_chord
    (Γ : Subgroup SL(2, ℝ)) [IsCancelSMul Γ ℍ] (C : Set ℍ) (o : ℍ)
    (hInv : Invariant Γ C) (hconv : GeodesicallyConvex C) (ho : o ∈ interior C)
    (hgeo : LocallyGeodesicBoundary C) {ι : Type*}
    (f : ι → ℂ →ᴬ[ℝ] ℝ)
    (hclosure : closure (klein '' fundamentalDomain Γ C o) = affineRegion f)
    (a b : ℂ) (ha : a ∈ affineRegion f) (hb : b ∈ affineRegion f) (hab : a ≠ b)
    (x : ℍ) (hx : klein x ∈ openSegment ℝ a b) (hxb : x ∈ frontier C)
    (γ : Γ) (hγ : γ ≠ 1) : dist x o ≠ dist x (γ • o) := by
  intro htie
  obtain ⟨P, hxP, hP⟩ := normalized_complete_boundary C hgeo x hxb
  let L := centerOrientedAffine (boundaryAxisAffine P) (klein o)
  have hsupport := boundaryAffine_domain_support C o hconv ho P hP
  have hL : ∀ w ∈ affineRegion f, L w ≤ 0 :=
    affine_nonpos_on_true_relative_closure Γ C o f hclosure L
      (fun y hy => hsupport.2 _ ⟨y, hy.2, rfl⟩)
  have hxzero : L (klein x) = 0 := (centerOrientedAffine_zero _ _ _).mpr
    ((boundaryAxisAffine_zero_iff P x).mpr hxP)
  have hLends := affine_zero_endpoints_of_openSegment L a b (klein x) hx
    (hL a ha) (hL b hb) hxzero
  have hA := deck_nonpos_on_true_relative_closure Γ C o f hclosure γ
  have hAends := distanceForm_zero_endpoints_of_openSegment o (γ • o) a b (klein x)
    hx (hA a ha) (hA b hb) ((dist_eq_iff_kleinDistanceForm_zero o (γ • o) x).mp htie)
  exact supported_chord_not_nonunit_bisector Γ o γ hγ L a b hab hLends.1 hLends.2
    hsupport.1 (hsupport.2 _ ⟨γ • o, hInv γ o (interior_subset ho), rfl⟩)
    hAends.1 hAends.2

end WP.Geometry.HyperbolicModel.ConvexDomain
