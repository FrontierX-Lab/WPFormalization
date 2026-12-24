import Papers.WP.Proof.Local.GenuineCutModuli.ActualStarCentralImage
import Papers.WP.Proof.Local.IntrinsicLift.CoreGroups
import Papers.WP.Proof.Local.DisjointCarriers.SewnCoreCoordinates
import Papers.WP.Proof.Local.BorderedSource.SameCorePrimitiveEquivalence
import Papers.WP.Proof.Critical.PantsClusterEmbedding

/-! Match the full ambient point maps and all surviving peripheral generators at once. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false

open Set Function MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal BigOperators

namespace WP.V5.Stage1.LiteralCutTransplant

open WP.RandomGeometry WP.V5.GenuineChildCut WP.V5.SourceCuspLabels
open WP.External.ShortFillingGeometry WP.External.ShortActualCutRealizationGeometry

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.Statements WP.V5.Local.CosetUnfolding WP.V5.Local.CutNielsen WP.V5.Local.CutTree
open WP.V5.Local.BorderedSource
open WP.V5.Local.MarkedReference WP.V5.Stage1.CoherentLift WP.V5.Stage1.DisjointCarriers
open WP.V5.Stage1.TrueCutRecording WP.V5.Spectral.ActualCuspCountProof
open WP.V5.BoundaryRelabelProposal WP.V5.Local.CoreMarking WP.V5.ActualCutFibre WP.V5.ReindexedCut
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut
open WP.Geometry.HyperbolicCusps

universe u v w z



open WP.V5.IntrinsicLift WP.V5.ActualCutFibres WP.Critical.PantsCluster
variable {B : BorderedGeometry.{u, v}} (hc : B.surface.domain = univ)
    (V Z : IntrinsicPiece B) {Γ Λ : SurfaceGroup}
    (C : CoreCoordinateRealization V.model.surface Γ)
    (D : CoreCoordinateRealization Z.model.surface Λ)

include hc C D in
theorem star_central_same_core
    (hi : (interior V.model.surface.domain).Nonempty)
    (hp : ∀ z ∈ V.model.surface.domain, V.point (V.model.surface.project z) = B.surface.project z)
    (hq : ∀ z ∈ Z.model.surface.domain, Z.point (Z.model.surface.project z) = B.surface.project z)
    (he : V.point '' intrinsicInterior V.model = Z.point '' intrinsicInterior Z.model) :
    ∃ (E : CoreCoordinateRealization Z.model.surface Γ) (d : sourceDeck B.surface),
      E.coordinate = d.val * C.coordinate ∧
      (∀ p : CorePoint Γ, V.point (C.point p) = Z.point (E.point p)) := by
  obtain ⟨d,_,h⟩ := sameImage_domain_and_deck B hc V Z 1 1 hi
    (by simpa only [one_smul] using hp) (by simpa only [one_smul] using hq) he
  rw [sourceDeck_eq_of_core _ Γ C,sourceDeck_eq_of_core _ Λ D,
    map_conj_comp,map_conj_comp,mul_one,one_mul] at h
  let E := D.preconjugate C.geometry _ (map_conj_cancel _ _ _ _ h)
  have hE : E.coordinate = d.val * C.coordinate := mul_inv_cancel_left _ _
  refine ⟨E,d,hE,?_⟩
  rintro ⟨_,x,hx,rfl⟩
  have hm (z : ℍ) (hz : z ∈ CoreCover.coreDomain Γ.val.group)
      {S : QuotientSurface.{u}} (K : CoreCoordinateRealization S Γ) :
      K.coordinate • z ∈ S.domain := by
    rw [K.domain_eq]
    exact ⟨z,hz,rfl⟩
  rw [C.point_projection x hx,E.point_projection x hx,hp _ (hm x hx C),hq _ (hm x hx E),
    hE,mul_smul,sourceDeck_project B.surface d (by rw [hc]; trivial)]

theorem star_central_trace {E : CoreCoordinateRealization Z.model.surface Γ}
    (hf : ∀ p : CorePoint Γ, V.point (C.point p) = Z.point (E.point p))
    (γ : V.model.curves.Primitive) :
    B.curves.trace (V.primitiveProjection γ) =
      B.curves.trace (Z.primitiveProjection (sameMarkedCorePrimitiveEquiv C E γ)) := by
  rw [intrinsicPiece_trace_projection,intrinsicPiece_trace_projection,
    (sameMarkedCorePrimitiveEquiv_length_trace C E γ).2,image_image]
  apply image_congr
  intro p _
  simpa only [Function.comp_apply,Equiv.apply_symm_apply] using hf (C.point.symm p)

end WP.V5.Stage1.LiteralCutTransplant
