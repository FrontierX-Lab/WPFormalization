import Papers.WP.Proof.AlgebraicGeometry.ActualRationalOpenSectionEvaluation

/-! The affine point defined by the original open evaluation is the original rational point. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] {X : Scheme.{0}} (U : X.Opens)
    (p : Spec (CommRingCat.of K) ⟶ U.toScheme)

/-- Taking the spectrum of the actual evaluation recovers the original point on this open. -/
theorem actualRationalOpenSectionEvaluation_spec :
    Spec.map (CommRingCat.ofHom (actualRationalOpenSectionEvaluation U p)) = p ≫ U.toSpecΓ := by
  let ψ := Scheme.ΓSpecIso (CommRingCat.of K)
  change Spec.map (U.topIso.inv ≫ p.appTop ≫ ψ.hom) = p ≫ U.toSpecΓ
  calc
    _ = Spec.map ψ.hom ≫ Spec.map p.appTop ≫ Spec.map U.topIso.inv := by
      simp only [Spec.map_comp, Category.assoc]
    _ = _ := by
      rw [show Spec.map ψ.hom = (Spec (CommRingCat.of K)).toSpecΓ from SpecMap_ΓSpecIso_hom _,
        ← Scheme.toSpecΓ_naturality_assoc, Scheme.Opens.toSpecΓ]

end WP.AlgebraicGeometry.MarkedCurves
