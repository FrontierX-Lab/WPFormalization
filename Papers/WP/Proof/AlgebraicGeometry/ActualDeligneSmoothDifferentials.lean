import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneGraphEquationTest
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneDerivativeSurjective

/-! Differentials generate the smooth canonical line before any specialization. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne

open WP.Geometry.SectionConormal
open WP.AlgebraicGeometry.ActualRelativeAffineCanonicalLine
open TensorProduct KaehlerDifferential Opposite
open scoped TensorProduct

namespace Adjunction

variable {R : Type} [CommRing R] {X : Scheme.{0}} [X.IsSeparated]
    {p : X ⟶ Spec (CommRingCat.of R)}
    (F : ∀ x : X, ActualRelativeCanonicalModuleFrame p x)

local notation "M" => actualCanonicalModuleAtlasLine F

theorem differential_span [Smooth p] {x : X} {U : X.Opens}
    (hU : IsAffineOpen U) (hx : U ≤ (F x).originalOpen) :
    Submodule.span Γ(X,U) (Set.range (actualValuationAtlasDerivative F hU hx)) =
      (⊤ : Submodule Γ(X,U) Γ(M,U)) := by
  let k := hU.fromSpec ≫ p
  let := actualAffineMapAlgebra k
  let A := Γ(X,U)
  let : Algebra.Smooth R A :=
    RingHom.smooth_algebraMap.mp ((HasRingHomProperty.Spec_iff (P := @Smooth)).mp
      (show Smooth (Spec.map (CommRingCat.ofHom (algebraMap R A))) from
        (actualAffineMapAlgebra_SpecMap k).symm ▸ (inferInstance : Smooth k)))
  let E := actualCanonicalModuleAtlasLine_affineSectionEquiv F hU hx
  have hd : Function.Surjective (derivative F hU hx) :=
    E.symm.surjective.comp (fundamental_surjective ((F x).overlapCanonicalLine hU hx))
  have he := congrArg (Submodule.map (derivative F hU hx)) (span_range_derivation R A)
  rw [Submodule.map_span, ← Set.range_comp, Submodule.map_top,
    LinearMap.range_eq_top.mpr hd] at he
  exact he

end Adjunction
end WP.AlgebraicGeometry.MarkedCurves.Deligne
