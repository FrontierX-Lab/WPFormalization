import Papers.WP.Proof.Geometry.Node.ProjectiveLineSchemeThreePointRigidity

/-! Rigidity of the actual projective line fixing its two ends and a nonzero affine marking. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Polynomial
open WP.Geometry WP.Geometry.ProjectiveNodeComponents WP.Geometry.ProjectiveLineSpecialPoints
open WP.Geometry.ProjectiveLineRigidity

namespace WP.AlgebraicGeometry.MarkedCurves

private theorem polynomialAutomorphism_eq_refl_of_eval_nonzero {K : Type} [Field K]
    (e : K[X] ≃ₐ[K] K[X]) (r : K) (hr : r ≠ 0)
    (h0 : Polynomial.eval 0 (e X) = 0) (hrEval : Polynomial.eval r (e X) = r) :
    e = AlgEquiv.refl := by
  have hp := Polynomial.eq_X_add_C_of_natDegree_le_one (PolynomialAutomorphism.image_X_natDegree e).le
  have hc0 : (e X).coeff 0 = 0 := by
    have hz := (congrArg (Polynomial.eval 0) hp).symm.trans h0
    simpa only [eval_add, eval_mul, eval_C, eval_X, mul_zero, zero_add] using hz
  have hc1 : (e X).coeff 1 = 1 := by
    have hs : (e X).coeff 1 * r = 1 * r := by
      have ho := (congrArg (Polynomial.eval r) hp).symm.trans hrEval
      simpa only [eval_add, eval_mul, eval_C, eval_X, hc0, add_zero, one_mul] using ho
    exact mul_right_cancel₀ hr hs
  apply AlgEquiv.coe_toAlgHom_injective
  apply Polynomial.algHom_ext
  change e X = X
  rw [hp, hc0, hc1]
  simp

/-- An actual fibre automorphism fixing its two attachment points and any
nonzero finite affine coordinate is the identity. -/
theorem projectiveLine_three_point_rigidity_of_nonzero_mark (K : Type) [Field K]
    (e : projectiveLine K ≅ projectiveLine K)
    (hK : e.hom ≫ NonzeroProjectiveLine.lineStructureMorphism K = NonzeroProjectiveLine.lineStructureMorphism K)
    (r : K) (hr : r ≠ 0)
    (h0 : affinePoint K 0 ≫ e.hom = affinePoint K 0)
    (hm : affinePoint K r ≫ e.hom = affinePoint K r)
    (hinf : infinityPoint K ≫ e.hom = infinityPoint K) :
    e = Iso.refl _ := by
  have ha := polynomialAutomorphism_eq_refl_of_eval_nonzero
    (spectrumAlgEquiv K (polynomialRestriction K e hinf)
      (polynomialRestriction_ground K e hinf hK)) r hr
    (restriction_eval K e hinf hK 0 h0) (restriction_eval K e hinf hK r hm)
  have hs : (polynomialRestriction K e hinf).hom = 𝟙 _ := by
    rw [← spectrumAlgEquiv_spec K _ (polynomialRestriction_ground K e hinf hK), ha]
    exact Spec.map_id _
  have hu : lineChartEmbedding K ≫ e.hom = lineChartEmbedding K ≫ 𝟙 _ := by
    rw [← polynomialRestriction_embedding K e hinf, hs, Category.id_comp, Category.comp_id]
  let : IsReduced (projectiveLine K) := ProjectiveLineGeometry.projectiveLine_reduced K
  let : IsProper (NonzeroProjectiveLine.lineStructureMorphism K) := lineStructure_proper K
  let : IsDominant (lineChartEmbedding K) := primary_dominant K
  apply Iso.ext
  exact ext_of_isDominant_of_isSeparated (NonzeroProjectiveLine.lineStructureMorphism K)
    (by change e.hom ≫ _ = 𝟙 _ ≫ _; simpa only [Category.id_comp] using hK) (lineChartEmbedding K) hu

end WP.AlgebraicGeometry.MarkedCurves
