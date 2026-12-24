import Papers.WP.Proof.AlgebraicGeometry.ActualMarkedAffineGenerator

/-! Computing the pullback of an affine conormal section from its defining equation. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

open WP.Geometry.Cohomology

open WP.Geometry.SectionConormal WP.Geometry.IntrinsicConormalMatching.Coherence

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.OneMarked

open WeierstrassProjective
open scoped WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective
local notation "X₁" => Spec (CommRingCat.of (Polynomial ℂ))
open WP.Geometry.GlobalConormal WP.Geometry.SectionConormal.Comparison
open scoped TensorProduct
local notation:max "aff " R:max => Spec (CommRingCat.of R)

theorem scalar_coefficient {X : Scheme.{0}} (a : Γ(X, ⊤)) :
    unitCoefficient (Scalars.multiply X a) = a := by
  unfold unitCoefficient
  rw [Scalars.multiply_value, one_mul]
  change X.presheaf.map (𝟙 (Opposite.op (⊤ : X.Opens))) a = a
  rw [CategoryTheory.Functor.map_id]
  rfl

variable {R A S B : Type} [CommRing R] [CommRing A] [CommRing S] [CommRing B]
    [Algebra R A] [Algebra S B] (ε : A →ₐ[R] R) (η : B →ₐ[S] S)
    (f : A →+* B) (g : aff S ⟶ aff R)
    (h : sectionMap η ≫ Spec.map (CommRingCat.ofHom f) = g ≫ sectionMap ε)
    (x : RingHom.ker ε.toRingHom) (y : RingHom.ker η.toRingHom)
    (c : B) (hc : f x = c * y.val)

local notation "φ" => Spec.map (CommRingCat.ofHom f)

include hc in
theorem generator_scaled :
    sectionImage (φ) (generator ε x) ≫ Comparison.beta (sectionMap ε) (sectionMap η) (φ) g h =
      Scalars.multiply (aff B) ((Scheme.ΓSpecIso (CommRingCat.of B)).inv c) ≫ generator η y := by
  apply (actualGlobalUnitSectionEquiv _).injective
  rw [actualGlobalUnitSectionEquiv_apply, actualGlobalUnitSectionEquiv_apply]
  apply BaseChange.inclusion_injective (sectionMap η) ⊤
  rw [generator_beta, generator_inclusion]
  change (φ).appTop ((Scheme.ΓSpecIso (CommRingCat.of A)).inv x.val) =
    unitCoefficient ((Scalars.multiply (aff B) ((Scheme.ΓSpecIso (CommRingCat.of B)).inv c) ≫
      generator η y) ≫ inclusion (sectionMap η))
  rw [Category.assoc, unitCoefficient_comp, scalar_coefficient]
  have hg : unitCoefficient (generator η y ≫ inclusion (sectionMap η)) =
      (Scheme.ΓSpecIso (CommRingCat.of B)).inv y.val := generator_inclusion η y
  rw [hg, ← map_mul, ← hc]
  exact (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom f))
    x.val).symm

include hc in
theorem conormal_scaled :
    sectionImage g (sectionImage (sectionMap ε) (generator ε x)) ≫
        conormalMap (sectionMap ε) (sectionMap η) (φ) g h =
      Scalars.multiply (aff S)
          ((sectionMap η).appTop ((Scheme.ΓSpecIso (CommRingCat.of B)).inv c)) ≫
        sectionImage (sectionMap η) (generator η y) := by
  rw [generator_conormal, generator_scaled ε η f g h x y c hc]
  simp only [sectionImage, Functor.map_comp]
  rw [multiply_pullback_inv_assoc]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.OneMarked
