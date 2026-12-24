import Papers.WP.Proof.Spectral.SinglePrimitiveCarrier.Axes
import Papers.WP.Proof.Spectral.Huang.UnmarkedOrbital.Filling

/-! The actual plane coordinate maps the full frontier. This is derived from
the literal core domain/projection equations, not a boundary-matching field. -/
noncomputable section
set_option autoImplicit false
universe u v
namespace WP.V5.UnmarkedOrbital
open Set WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.BorderedSource
open WP.V5.Spectral.NativeCoreConjugacyProof WP.V5.Stage1.PrimitiveCarrier
open scoped UpperHalfPlane MatrixGroups

/-- Actual group conjugacy gives equality of the whole physical intrinsic
boundary sets, including the empty boundary case. -/
theorem native_intrinsicBoundary {B E:BorderedGeometry.{u,v}} {Gamma Lambda:SurfaceGroup}
    (CS:CoreCoordinateRealization B.surface Gamma)
    (CU:CoreCoordinateRealization E.surface Lambda) (C:PSL2)
    (hC:Gamma.val.group.map (MulAut.conj C).toMonoidHom=Lambda.val.group) :
    nativePointIsometry CS CU C hC '' intrinsicBoundary B=intrinsicBoundary E := by
  have hfront:nativePlane CS CU C '' frontier B.surface.domain=frontier E.surface.domain:=by
    exact ((nativePlane CS CU C).toHomeomorph.image_frontier B.surface.domain).trans
      (congrArg frontier (native_domain_map CS CU C hC))
  have hclosed (z:ℍ) (hz:z∈frontier B.surface.domain):z∈B.surface.domain:=
    (frontier_subset_closure.trans_eq B.surface.domain_closed.closure_eq) hz
  apply Subset.antisymm
  · rintro p ⟨q,⟨z,hz,rfl⟩,rfl⟩
    refine ⟨nativePlane CS CU C z,?_,(native_projection CS CU C hC z (hclosed z hz)).symm⟩
    rw [←hfront]
    exact ⟨z,hz,rfl⟩
  · rintro p ⟨z,hz,rfl⟩
    rw [←hfront] at hz
    obtain ⟨w,hw,rfl⟩:=hz
    refine ⟨B.surface.project w,⟨w,hw,rfl⟩,?_⟩
    exact native_projection CS CU C hC w (hclosed w hw)

end WP.V5.UnmarkedOrbital
