import Papers.WP.Proof.AlgebraicGeometry.ActualConicInverseTransition

/-! Gluing across the genuine affine charts of the projective conic. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry WP.Geometry.ProjectiveNodeComponents WP.Geometry.NonzeroProjectiveLine
open WP.Geometry.ProjectiveZeroFiber WP.Geometry.ProjectiveSmoothing WP.Geometry.NodeAlgebra
open WP.Geometry.ProjectiveMarkedSmoothing
open scoped WP.Geometry.ProjectiveZeroFiber WP.Geometry.ProjectiveSmoothing

namespace WP.AlgebraicGeometry.MarkedCurves.FourChart.LocalNode

variable {R : Type} [CommRing R]
local notation "P" => Polynomial (Polynomial ℂ)
local notation "L" => Spec (CommRingCat.of P)
local notation "Q" => ProjectiveSmoothing.structureMorphism ℂ
local notation "Z" => familyZEmbedding ℂ
local notation "W" => familyInfinityEmbedding ℂ
local notation "X" => (Polynomial.X : P)

theorem node_preimage (b : Bool) (φ : P →+* R) :
    node φ ⁻¹ᵁ (W b).opensRange = PrimeSpectrum.basicOpen (φ (branch b)) := by
  rw [node, familyInfinityEmbedding_range, familyInfinityOpen, Scheme.Hom.comp_preimage,
    zEmbedding_preimage_chart]
  erw [SpecMap_preimage_basicOpen]
  cases b <;> rfl

theorem infinity_preimage (b : Bool) (ψ : P →+* R) :
    infinity b ψ ⁻¹ᵁ (Z).opensRange = PrimeSpectrum.basicOpen (ψ X) := by
  rw [infinity, familyZEmbedding_range, Scheme.Hom.comp_preimage]
  change Spec.map _ ⁻¹ᵁ W b ⁻¹ᵁ standardChart ℂ 2 = _
  rw [infinityEmbedding_preimage_chart]
  erw [SpecMap_preimage_basicOpen]
  cases b <;> rfl

private theorem ring_lift (b : Bool) (φ : P →+* R) (h : IsUnit (φ (branch b))) :
    ∃ ψ : P →+* R, node φ = infinity b ψ := by
  have hs : Set.range (node φ) ⊆ Set.range (W b) := by
    rintro _ ⟨x, rfl⟩
    change x ∈ node φ ⁻¹ᵁ (W b).opensRange
    rw [node_preimage]
    change x ∈ PrimeSpectrum.basicOpen (φ (branch b))
    exact (PrimeSpectrum.mem_basicOpen _ x).mpr fun hx =>
      x.isPrime.ne_top (x.asIdeal.eq_top_of_isUnit_mem hx h)
  let f := IsOpenImmersion.lift (W b) (node φ) hs
  exact ⟨(Spec.preimage f).hom, by
    change node φ = Spec.map (Spec.preimage f) ≫ W b
    rw [Spec.map_preimage]
    exact (IsOpenImmersion.lift_fac _ _ _).symm⟩

theorem infinity_ext {b : Bool} {φ ψ : P →+* R}
    (h : infinity b φ ≫ Q = infinity b ψ ≫ Q) (hc : φ X = ψ X) : φ = ψ := by
  unfold infinity at h
  rw [Category.assoc, Category.assoc, familyInfinityEmbedding_base,
    ProjectiveInfinityZero.polynomialBase, ← Spec.map_comp, ← Spec.map_comp] at h
  exact Polynomial.ringHom_ext' (congrArg CommRingCat.Hom.hom (Spec.map_injective h)) hc

/-- Matching the base coordinate and the inverse-coordinate transition suffices
to glue the two maps to the original total space. -/
theorem transition_iff (b : Bool) (φ ψ : P →+* R)
    (h : node φ ≫ Q = infinity b ψ ≫ Q) :
    node φ = infinity b ψ ↔ φ (branch b) * ψ X = 1 := by
  refine ⟨inverse_transition b φ ψ, fun he => ?_⟩
  have hu := IsUnit.of_mul_eq_one _ he
  obtain ⟨w, hw⟩ := ring_lift b φ hu
  have hx := inverse_transition b φ w hw
  rw [hw] at h
  rw [hw, infinity_ext h (hu.mul_left_cancel (hx.trans he.symm))]

end WP.AlgebraicGeometry.MarkedCurves.FourChart.LocalNode
