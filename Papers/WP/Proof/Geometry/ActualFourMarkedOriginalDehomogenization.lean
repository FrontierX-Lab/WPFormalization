import Papers.WP.Proof.Geometry.Node.ProjectiveSmoothingInfinityCharts
import Papers.WP.Proof.Geometry.Node.OriginalMarkedCartierCharts
import Papers.WP.Proof.Geometry.Node.ProjectiveZeroInfinityComparison

/-! Original affine coordinate evaluation on the coefficient extension of
the four-marked conic's genuine homogeneous algebra. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Polynomial HomogeneousLocalization
open scoped TensorProduct WP.Geometry.ProjectiveSmoothing
open WP.Geometry.OriginalMarkedCartier WP.Geometry.ProjectiveNodeComponents

namespace WP.Geometry.GlobalConormal

variable (K : Type) [Field K]

private abbrev B := ProjectiveSmoothing.Base K
private abbrev S := markedBaseRing K
private abbrev A := ProjectiveSmoothing.CoordinateRing K

/-- Evaluation in the original polynomial chart before the collision divisor is inverted. -/
def originalPolynomialDehomogeneous (b : Bool) : A K →ₐ[B K] Polynomial (B K) :=
  if b then (ProjectiveSmoothing.xDehomogeneous K).comp (ProjectiveSmoothing.quotientSwap K)
  else ProjectiveSmoothing.xDehomogeneous K

/-- The genuine polynomial evaluation, extending the original affine
dehomogenization to the marked coefficient ring. -/
def markedConicPolynomialDehomogeneous (b : Bool) :
    S K ⊗[B K] A K →ₐ[S K] Polynomial (S K) :=
  Algebra.TensorProduct.lift (Algebra.ofId (S K) (Polynomial (S K)))
    ((Polynomial.mapAlgHom (Algebra.ofId (B K) (S K))).comp
      (originalPolynomialDehomogeneous K b)) (fun _ _ => Commute.all _ _)

theorem markedConicPolynomialDehomogeneous_tmul (b : Bool) (r : S K) (p : A K) :
    markedConicPolynomialDehomogeneous K b (r ⊗ₜ[B K] p) =
      C r * Polynomial.map (algebraMap (B K) (S K)) (originalPolynomialDehomogeneous K b p) := by
  rw [markedConicPolynomialDehomogeneous, Algebra.TensorProduct.lift_tmul]
  rfl

/-- The original X and Y affine charts retain their literal coordinate
tuples after the collision divisor is inverted. -/
theorem markedConicPolynomialDehomogeneous_variable (b : Bool) (j : Fin 3) :
    markedConicPolynomialDehomogeneous K b (1 ⊗ₜ[B K] ProjectiveSmoothing.variableClass K j) =
      if b then ![C (markedParameter K) * X ^ 2, 1, X] j
      else ![1, C (markedParameter K) * X ^ 2, X] j := by
  rw [markedConicPolynomialDehomogeneous_tmul, map_one, one_mul]
  cases b
  · simp only [originalPolynomialDehomogeneous, Bool.false_eq_true, ite_false,
      ProjectiveSmoothing.xDehomogeneous_variable]
    fin_cases j
    · exact Polynomial.map_one _
    · change Polynomial.map (algebraMap (B K) (S K)) (C (X : B K) * X ^ 2) = _
      rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X]
      rfl
    · exact Polynomial.map_X _
  · simp only [originalPolynomialDehomogeneous, ite_true, AlgHom.comp_apply,
      ProjectiveSmoothing.quotientSwap_variable, ProjectiveSmoothing.xDehomogeneous_variable]
    fin_cases j
    · change Polynomial.map (algebraMap (B K) (S K)) (C (X : B K) * X ^ 2) = _
      rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X]
      rfl
    · exact Polynomial.map_one _
    · exact Polynomial.map_X _

/-- The evaluation agrees with the original projective chart's full degree-zero map. -/
theorem originalPolynomialDehomogeneous_away (b : Bool) (n : ℕ) (p : A K)
    (hp : p ∈ ProjectiveSmoothing.grading K (n • (1 : ℕ))) :
    ProjectiveZeroFiber.familyInfinityEquiv K b (Away.mk (ProjectiveSmoothing.grading K)
      (ProjectiveSmoothing.variableClass_degree_one K (activeIndex b)) n p hp) =
      originalPolynomialDehomogeneous K b p := by
  cases b
  · exact ProjectiveSmoothing.xChartToPolynomial_mk K n p hp
  · let e := ProjectiveSmoothing.swapGraded K
    let v := ProjectiveSmoothing.variableClass K
    have h₀ : e (v 1) = v 0 := ProjectiveSmoothing.quotientSwap_variable K 1
    have h₁ : ProjectiveSmoothing.yToXChart K (Away.mk (ProjectiveSmoothing.grading K)
          (ProjectiveSmoothing.variableClass_degree_one K 1) n p hp) =
        Away.mk (ProjectiveSmoothing.grading K)
          (ProjectiveSmoothing.variableClass_degree_one K 0) n (e p) (e.map_mem hp) := by
      apply HomogeneousLocalization.val_injective
      change Localization.mk (e p) ⟨e (v 1 ^ n), _⟩ =
        Localization.mk (e p) ⟨v 0 ^ n, _⟩
      simp only [map_pow, h₀]
    change ProjectiveSmoothing.xChartToPolynomial K
      (ProjectiveSmoothing.yToXChart K (Away.mk (ProjectiveSmoothing.grading K)
        (ProjectiveSmoothing.variableClass_degree_one K 1) n p hp)) = _
    rw [h₁]
    exact ProjectiveSmoothing.xChartToPolynomial_mk K n _ _

/-- The active homogeneous coordinate evaluates to one on its own original
marked polynomial chart. -/
theorem markedConicPolynomialDehomogeneous_active (b : Bool) :
    markedConicPolynomialDehomogeneous K b
      (1 ⊗ₜ[B K] ProjectiveSmoothing.variableClass K (activeIndex b)) = 1 := by
  cases b <;> rw [markedConicPolynomialDehomogeneous_variable] <;> rfl

end WP.Geometry.GlobalConormal
