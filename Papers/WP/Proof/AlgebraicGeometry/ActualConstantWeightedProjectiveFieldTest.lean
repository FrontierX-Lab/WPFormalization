import Papers.WP.Proof.AlgebraicGeometry.ActualConstantWeightedProjectiveMatrixAction
import Papers.WP.Proof.AlgebraicGeometry.ActualConstantSchemeFieldSectionTests

/-! The original projective matrix acts on the actual field fibre of a parameter point. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open WP.AlgebraicGeometry

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K D ι : Type} [Field K] [CommRing D] [Algebra K D]
    [Fintype ι] [DecidableEq ι] (d : ℕ)

private abbrev W := weightedHomogeneousSubmodule K (fun _ : ι => d)
local notation "G" => W (K := K) (ι := ι) d
local instance constantWeightedProjectiveFieldTestGrading :
    GradedAlgebra G :=
  weightedGradedAlgebra _ _

private abbrev ground := gradedProjToCoefficients G
private abbrev E (R : Type) [CommRing R] [Algebra K R] :=
  actualWeightedProjectiveCartesianModel (R := K) (S := R) (fun _ : ι => d)

omit [Fintype ι] [DecidableEq ι] in
private theorem fieldTest_cartesian (x : D →ₐ[K] K) :
    actualConstantSchemeFieldTest (ground (K := K) (ι := ι) d) x =
      (E (K := K) (ι := ι) d K).hom ≫ actualConstantSchemeTestMorphism (ground d) x := by
  apply pullback.hom_ext
  · simp only [Category.assoc, actualConstantSchemeTestMorphism_fst,
      actualWeightedProjectiveCartesianModel_hom_fst_assoc, actualConstantSchemeFieldTest,
      pullback.lift_fst]
  · simp only [Category.assoc, actualConstantSchemeTestMorphism_snd,
      actualWeightedProjectiveCartesianModel_hom_snd, actualConstantSchemeFieldTest,
      pullback.lift_snd, actualWeightedProjectiveScalarMap_id]

set_option maxHeartbeats 1100000 in
-- Identify the actual field test with the same literal Cartesian projective scheme.
/-- A field-point evaluation of the matrix is the original projective action
on the actual field fibre of the universal Cartesian projective scheme. -/
theorem actualConstantWeightedProjectiveMatrixIso_fieldTest (x : D →ₐ[K] K)
    (M N : Matrix ι ι D) (hMN : M * N = 1) (hNM : N * M = 1) :
    let v := actualWeightedProjectiveMatrixIso d (M.map x) (N.map x)
      (actualProjectiveMatrix_mul_eq_one_of_ringHom x.toRingHom M N hMN)
      (actualProjectiveMatrix_mul_eq_one_of_ringHom x.toRingHom N M hNM)
    let u := actualConstantWeightedProjectiveMatrixIso (K := K) d M N hMN hNM
    let t := actualConstantSchemeFieldTest (ground (K := K) (ι := ι) d) x
    v.hom ≫ t = t ≫ u.hom := by
  dsimp only
  let v := actualWeightedProjectiveMatrixIso d (M.map x) (N.map x)
    (actualProjectiveMatrix_mul_eq_one_of_ringHom x.toRingHom M N hMN)
    (actualProjectiveMatrix_mul_eq_one_of_ringHom x.toRingHom N M hNM)
  let θ := actualConstantWeightedProjectiveMatrixIso (K := K) d
    (M.map x) (N.map x) (actualProjectiveMatrix_mul_eq_one_of_ringHom x.toRingHom M N hMN)
    (actualProjectiveMatrix_mul_eq_one_of_ringHom x.toRingHom N M hNM)
  let e := E (K := K) (ι := ι) d K
  let t := actualConstantSchemeTestMorphism (ground (K := K) (ι := ι) d) x
  have h₀ : e.hom ≫ θ.hom = v.hom ≫ e.hom := by
    change e.hom ≫ e.inv ≫ v.hom ≫ e.hom = _
    rw [Iso.hom_inv_id_assoc]
  have h₁ := actualConstantWeightedProjectiveMatrixIso_natural d x M N hMN hNM
  change θ.hom ≫ t = _ at h₁
  rw [fieldTest_cartesian]
  change v.hom ≫ e.hom ≫ t = (e.hom ≫ t) ≫ _
  rw [← Category.assoc, ← h₀, Category.assoc, h₁, Category.assoc]

end WP.AlgebraicGeometry.MarkedCurves
