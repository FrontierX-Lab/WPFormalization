import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneSmoothDifferentials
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

theorem differential_span_local {x : X} {U : X.Opens}
    (hU : IsAffineOpen U) (hx : U ≤ (F x).originalOpen)
    {W : X.Opens} [Smooth (W.ι ≫ p)] (hW : U ≤ W) :
    Submodule.span Γ(X, U) (Set.range (actualValuationAtlasDerivative F hU hx)) =
      (⊤ : Submodule Γ(X, U) Γ(M, U)) := by
  let k := hU.fromSpec ≫ p
  have hr : Set.range hU.fromSpec ⊆ Set.range W.ι := by
    rw [hU.range_fromSpec, W.range_ι]
    exact hW
  let l := IsOpenImmersion.lift W.ι hU.fromSpec hr
  have he : l ≫ W.ι = hU.fromSpec := IsOpenImmersion.lift_fac _ _ _
  let _ : IsOpenImmersion (l ≫ W.ι) := he.symm ▸ (inferInstance : IsOpenImmersion hU.fromSpec)
  let _ : IsOpenImmersion l := IsOpenImmersion.of_comp l W.ι
  let _ : Smooth k := by
    change Smooth (hU.fromSpec ≫ p)
    rw [← he, Category.assoc]
    infer_instance
  let := actualAffineMapAlgebra k
  let A := Γ(X, U)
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
