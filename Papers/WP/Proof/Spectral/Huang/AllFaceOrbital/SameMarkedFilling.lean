import Papers.WP.Proof.Local.BorderedSource.SameCorePrimitiveEquivalence
import Papers.WP.Proof.Local.BorderedSource.OneCuffCoreInvariance
import Papers.WP.Proof.Spectral.Funnel.NativeCoreRouting.CrossUniverseFilling
import Papers.WP.Proof.Spectral.Huang.UnmarkedOrbital.Parts
import Papers.WP.Proof.Local.BoundaryWords.SourceTraces

/-! The literal topological filling predicate and the physical repetition
sum are preserved by the genuine same-marked quotient correspondence. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set
universe u v x y

namespace WP.V5.AllFaceOrbital

open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortFullFillingGeometry
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.BorderedSource
open WP.V5.Spectral.NativeCoreRouting WP.V5.UnmarkedOrbital WP.V5.Local.BoundaryWords
open WP.Critical.ShortConfiguration

variable {B : BorderedGeometry.{u, v}} {D : BorderedGeometry.{x, y}} {Γ : SurfaceGroup}
  (C : CoreCoordinateRealization B.surface Γ) (K : CoreCoordinateRealization D.surface Γ)
  (R : BoundaryRealization B) (S : BoundaryRealization D)

theorem sameMarkedCore_fullFilling_iff (γ : B.curves.Primitive) :
    FullFilling B R γ ↔ FullFilling D S (sameMarkedCorePrimitiveEquiv C K γ) := by
  let := metricSpaceFromSpecification Γ C.geometry
  let e := (C.pointIsometry.symm.trans K.pointIsometry).toHomeomorph
  have ht : e '' intrinsicBoundary B = intrinsicBoundary D := by
    change (K.point ∘ C.point.symm) '' intrinsicBoundary B = intrinsicBoundary D
    rw [←C.image_marked_core_boundary,←K.image_marked_core_boundary,image_image]
    simp
  obtain ⟨indices,hIndices⟩ := finite_parts_homeomorph
    (fun i => B.curves.trace (R.curve i)) (fun j => D.curves.trace (S.curve j))
    (fun i => primitiveTrace_isCompact B (R.curve i))
    (fun j => primitiveTrace_isCompact D (S.curve j))
    (fun i => primitive_trace_preconnected B (R.curve i))
    (fun j => primitive_trace_preconnected D (S.curve j))
    (fun i => primitive_trace_nonempty B (R.curve i))
    (fun j => primitive_trace_nonempty D (S.curve j)) R.disjoint S.disjoint e
    (by rwa [R.cover,S.cover])
  let δ := sameMarkedCorePrimitiveEquiv C K γ
  have hT : e '' B.curves.trace γ = D.curves.trace δ :=
    (sameMarkedCorePrimitiveEquiv_length_trace C K γ).2.symm
  have hInv (j : Fin D.boundaries) :
      e.symm '' D.curves.trace (S.curve j) = B.curves.trace (R.curve (indices.symm j)) := by
    have h := hIndices (indices.symm j)
    rw [indices.apply_symm_apply] at h
    rw [←h,image_image]
    simp only [e.symm_apply_apply,image_id']
  have hTInv : e.symm '' D.curves.trace δ = B.curves.trace γ := by
    rw [←hT,image_image]
    simp only [e.symm_apply_apply,image_id']
  exact ⟨fullFilling_of_homeomorph_trace_across e R S indices hIndices γ δ hT,
    fullFilling_of_homeomorph_trace_across e.symm S R indices.symm hInv δ γ hTInv⟩

end WP.V5.AllFaceOrbital
