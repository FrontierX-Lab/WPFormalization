import Papers.WP.Proof.Spectral.Huang.WeakCarrierArea
import Papers.WP.Proof.Spectral.Huang.WeakCarrierTransport
import Papers.WP.Proof.Geometry.CoherentSL.Chosen
import Papers.WP.Proof.Geometry.ActualCoreDoubleSeam.Factories
import Papers.WP.Proof.Critical.PrimitiveCount

/-! Comparison with the original geometric half of the reflection double. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
universe u v w
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Spectral.RecordsProof
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortFullFillingGeometry WP.Critical.PrimitivePacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Stage1 WP.V5.Stage1.CoherentLift
open WP.V5.Stage1.BorderedClassics WP.Geometry.HyperbolicModel ConvexDomain

section
variable (B : BorderedGeometry.{u, v}) (l : SL2Lift (sourceDeck B.surface))
local instance deckDiscrete : DiscreteTopology l.group := source_lift_discrete B.surface l
local instance deckFree : IsCancelSMul l.group ℍ := source_lift_free B.surface l
local notation "K" => B.surface.domain
local notation "hi" => source_invariant B.surface l
local notation "hc" => B.surface.domain_closed
local notation "hv" => B.surface.domain_convex

private theorem physical_equiv (hI : (interior K).Nonempty)
    (hgeo : LocallyGeodesicBoundary K)
    (hf : OrbitSurface.area l.group (imageDomain l.group K) ≠ ⊤)
    (S : QuotientSurface.{0}) (hS : S = quotientSurface l.group K hi hc hv hI hgeo hf) :
    ∃ e : B.surface.Point ≃ₜ S.Point, ∀ x ∈ K, e (B.surface.project x) = S.project x := by
  subst S
  refine ⟨(sourceOrbitEquiv B.surface l).toHomeomorph, ?_⟩
  intro x hx
  apply Subtype.ext
  exact (sourceOrbit_project B.surface l hx).trans
    (quotientSurface_projection_value l.group K hi hc hv hI hgeo hf x hx).symm

/-- The comparison only needs an upper bound for the physical mass.
The full-boundary measure of the input need never be determined. -/
theorem physical_transfer (R : BoundaryRealization B) (hI : (interior K).Nonempty)
    (hgeo : LocallyGeodesicBoundary K)
    (hf : OrbitSurface.area l.group (imageDomain l.group K) ≠ ⊤)
    (M : BorderedGeometry.{0, 0}) (Q : BoundaryRealization M)
    (hM : M.surface = quotientSurface l.group K hi hc hv hI hgeo hf) :
    (M.negativeEuler : ℝ) ≤ (B.negativeEuler : ℝ) ∧
    (∀ T, (B.curves.short T).card ≤ (M.curves.short T).card) ∧
    boundaryLength R ≤ boundaryLength Q ∧
    ∀ γ : B.curves.Primitive, FullFilling B R γ →
      ∃ δ : M.curves.Primitive, FullFilling M Q δ ∧ M.curves.length δ = B.curves.length γ := by
  have hG : B.surface.Γ = M.surface.Γ := by
    rw [hM]
    exact (source_deck_image_eq B.surface l).symm
  have hD : K = M.surface.domain := by rw [hM]; rfl
  obtain ⟨e, he⟩ := physical_equiv B l hI hgeo hf M.surface hM
  refine ⟨?_, transport_fillings B M hG hD e he hI R Q⟩
  have hArea : M.surface.area univ ≤ B.surface.area univ := by
    rw [hM]
    exact (canonicalArea_univ l.group K hi hc).trans_le (physical_area_le B l hI)
  have h := ENNReal.toReal_mono B.surface.finite_area hArea
  rw [M.gauss_bonnet, B.gauss_bonnet, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by positivity)] at h
  exact le_of_mul_le_mul_left h (by positivity)

end

/-- The short-curve packing bound on arbitrary marked convex domains with
interior, using the physical area comparison and the reflection double. -/
theorem weak_interior_short_card (B : BorderedGeometry.{u, v}) (R : BoundaryRealization B)
    (ho : (interior B.surface.domain).Nonempty) (T : ℝ) :
    (B.curves.short T).card ≤ primitiveCountBound (4 * Real.pi * (B.negativeEuler : ℝ)) T := by
  obtain ⟨o, ho⟩ := ho
  let l := chosenSourceLift B.surface
  let := source_lift_discrete B.surface l
  let := source_lift_free B.surface l
  let K := B.surface.domain
  have hi := source_invariant B.surface l
  have hc := B.surface.domain_closed
  have hv := B.surface.domain_convex
  have hgeo := surface_local_boundary B.surface ⟨o, ho⟩
  have hB := physical_boundary_compact B l R
  have hf : OrbitSurface.area l.group (imageDomain l.group K) ≠ ⊤ :=
    ne_of_lt ((physical_area_le B l ⟨o, ho⟩).trans_lt (lt_top_iff_ne_top.mpr B.surface.finite_area))
  let M := CoreDoubleSeam.borderedGeometry l.group K hi hc hv hgeo o ho hB hf
  let D := CoreDoubleSeam.doublingClassics l.group K hi hc hv hgeo o ho hB hf
  let Q := CoreDoubleSeam.boundaryRealization l.group K hi hc hv hgeo o ho hB hf
  have hM := CoreDoubleSeam.borderedGeometry_surface l.group K hi hc hv hgeo o ho hB hf
  obtain ⟨hneg, hcount, _, _⟩ := physical_transfer B l R ⟨o, ho⟩ hgeo hf M Q hM
  exact ((hcount T).trans (short_card_le_double M D T)).trans
    (complete_short_card_bound D.curves D.packing _ T (double_area_bound M D _ hneg))

end WP.V5.Spectral.RecordsProof
