import Papers.WP.Proof.AlgebraicGeometry.ActualAffineCanonicalLineExtension
import Papers.WP.Proof.AlgebraicGeometry.ActualEtaleDifferentialMapDetection
import Mathlib.AlgebraicGeometry.Modules.Tilde

/-! The original fundamental differential sections detect maps of the
actual affine associated canonical line. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory KaehlerDifferential TensorProduct
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves

variable {A T : CommRingCat.{0}} {K : Type} [Field K]
  [Algebra K A] [Algebra K T] [Algebra A T]
  [IsScalarTower K A T] [Algebra.Etale A T]

set_option maxHeartbeats 1300000 in
-- Étale differential detection reduces the canonical extension to literal original derivatives.
/-- Two linear maps out of the extended original canonical module
agree if they agree on the literal original fundamental sections. -/
theorem actualAffineCanonicalLinearMaps_eq_of_fundamental
    (L : ActualRelativeAffineCanonicalLine K A) {Q : ModuleCat.{0} T}
    (b : T ≃ₗ[T] Q)
    {f g : T ⊗[A] L.coefficientModule →ₗ[T] Q}
    (h : ∀ x : A, f ((1 : T) ⊗ₜ[A] L.fundamental (D K A x)) =
      g ((1 : T) ⊗ₜ[A] L.fundamental (D K A x))) : f = g := by
  apply L.extensionFundamental_comp_injective b
  apply actualEtaleDifferentialMap_eq_of_ground_D (A := A)
  intro x
  change f (L.extensionFundamental (T := T) (D K T (algebraMap A T x))) =
    g (L.extensionFundamental (T := T) (D K T (algebraMap A T x)))
  have hμ : L.extensionFundamental (T := T) (D K T (algebraMap A T x)) =
      (1 : T) ⊗ₜ[A] L.fundamental (D K A x) := by
    change (AlgebraTensorModule.lTensor T T L.fundamental)
      ((tensorKaehlerEquivOfFormallyEtale K A T).symm (D K T (algebraMap A T x))) = _
    rw [tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap, AlgebraTensorModule.lTensor_tmul]
  rw [hμ]
  exact h x

set_option maxHeartbeats 1450000 in
-- The actual top section of the associated module is read by its natural affine isomorphism.
/-- On the actual affine canonical line, the original fundamental
sections determine a map into an associated framed line. -/
theorem actualAffineCanonicalAssociatedMaps_eq_of_fundamental
    (L : ActualRelativeAffineCanonicalLine K A) {Q : ModuleCat.{0} T}
    (b : T ≃ₗ[T] Q)
    {f g : tilde (R := T) (ModuleCat.of T (T ⊗[A] L.coefficientModule)) ⟶ tilde (R := T) Q}
    (h : ∀ x : A,
      let w := (tilde.isoTop (R := T) (ModuleCat.of T (T ⊗[A] L.coefficientModule))).hom
        ((1 : T) ⊗ₜ[A] L.fundamental (D K A x))
      (moduleSpecΓFunctor (R := T)).map f w = (moduleSpecΓFunctor (R := T)).map g w) :
    f = g := by
  let P := ModuleCat.of T (T ⊗[A] L.coefficientModule)
  let E := tilde.fullyFaithfulFunctor (R := T)
  let Γ₀ := moduleSpecΓFunctor (R := T)
  let f₀ : P ⟶ Q := E.preimage f
  let g₀ : P ⟶ Q := E.preimage g
  have hf : (tilde.functor T).map f₀ = f := E.map_preimage f
  have hg : (tilde.functor T).map g₀ = g := E.map_preimage g
  have hlin : f₀ = g₀ := by
    apply ModuleCat.hom_ext
    apply actualAffineCanonicalLinearMaps_eq_of_fundamental L b
    intro x
    let u := (1 : T) ⊗ₜ[A] L.fundamental (D K A x)
    apply (ConcreteCategory.bijective_of_isIso (tilde.isoTop Q).hom).injective
    have hF := ConcreteCategory.congr_hom (tilde.toTildeΓNatIso.hom.naturality f₀) u
    have hG := ConcreteCategory.congr_hom (tilde.toTildeΓNatIso.hom.naturality g₀) u
    change (tilde.isoTop Q).hom (f₀ u) = Γ₀.map ((tilde.functor T).map f₀)
      ((tilde.isoTop P).hom u) at hF
    change (tilde.isoTop Q).hom (g₀ u) = Γ₀.map ((tilde.functor T).map g₀)
      ((tilde.isoTop P).hom u) at hG
    rw [hF, hG, hf, hg]
    exact h x
  rw [← hf, ← hg, hlin]

end WP.AlgebraicGeometry.MarkedCurves
