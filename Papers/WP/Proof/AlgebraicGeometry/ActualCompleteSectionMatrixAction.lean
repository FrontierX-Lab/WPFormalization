import Papers.WP.Proof.AlgebraicGeometry.ActualProjChartReadout
import Papers.WP.Proof.AlgebraicGeometry.ActualWeightedProjectiveMatrixAction
import Papers.WP.Proof.AlgebraicGeometry.ProjectiveGradedTransitionIso
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! Pullback on a complete homogeneous basis induces the actual ambient projective matrix. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory HomogeneousIdeal MvPolynomial
open WP.AlgebraicGeometry

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K A ι : Type} [CommRing K] [CommRing A] [Algebra K A] [Fintype ι] [DecidableEq ι]
    (G : ℕ → Submodule K A) [GradedAlgebra G] (d : ℕ) (b : Module.Basis ι K (G d))

private abbrev W := weightedHomogeneousSubmodule K (fun _ : ι => d)
local notation "P" => W (K := K) (ι := ι) d
local instance completeSectionMatrixActionGrading : GradedAlgebra P := weightedGradedAlgebra _ _

/-- The original homogeneous polynomial ring maps to the framed section ring
by evaluating the individual coordinates in the given complete degree. -/
abbrev actualCompleteSectionCoordinates : P →+*ᵍ G :=
  actualWeightedPolynomialSectionMap G (fun _ => d) (fun j => (b j).val) (fun j => (b j).property)

variable (e : A ≃ₐ[K] A) (h : ∀ k x, e x ∈ G k ↔ x ∈ G k)

private def degreeEquiv : G d ≃ₗ[K] G d where
  toFun x := ⟨e x, (h _ _).2 x.property⟩
  invFun x := ⟨e.symm x, (h _ _).1 (by rw [e.apply_symm_apply]; exact x.property)⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x)
  right_inv x := Subtype.ext (e.apply_symm_apply x)
  map_add' x y := Subtype.ext (map_add e (x : A) (y : A))
  map_smul' k x := Subtype.ext (map_smul e k (x : A))

/-- Each row gives the actual coefficients of the pullback of its corresponding section. -/
def actualCompleteSectionMatrix : Matrix ι ι K :=
  Matrix.transpose (LinearMap.toMatrix b b (degreeEquiv G d e h).toLinearMap)

/-- The inverse pullback gives the literal inverse matrix. -/
def actualCompleteSectionInverseMatrix : Matrix ι ι K :=
  Matrix.transpose (LinearMap.toMatrix b b (degreeEquiv G d e h).symm.toLinearMap)

omit [GradedAlgebra G] in
/-- The two matrices obtained from the actual inverse section equivalences multiply to one. -/
theorem actualCompleteSectionMatrix_mul_inverse :
    actualCompleteSectionMatrix G d b e h * actualCompleteSectionInverseMatrix G d b e h = 1 := by
  let D := degreeEquiv G d e h
  have hd : D.symm.toLinearMap.comp D.toLinearMap = LinearMap.id :=
    LinearMap.ext fun x => D.symm_apply_apply x
  rw [actualCompleteSectionMatrix, actualCompleteSectionInverseMatrix, ← Matrix.transpose_mul,
    ← LinearMap.toMatrix_comp b b b, hd, LinearMap.toMatrix_id, Matrix.transpose_one]

omit [GradedAlgebra G] in
/-- The actual inverse section matrix also multiplies to one in the other order. -/
theorem actualCompleteSectionInverseMatrix_mul_matrix :
    actualCompleteSectionInverseMatrix G d b e h * actualCompleteSectionMatrix G d b e h = 1 := by
  let D := degreeEquiv G d e h
  have hd : D.toLinearMap.comp D.symm.toLinearMap = LinearMap.id :=
    LinearMap.ext fun x => D.apply_symm_apply x
  rw [actualCompleteSectionMatrix, actualCompleteSectionInverseMatrix, ← Matrix.transpose_mul,
    ← LinearMap.toMatrix_comp b b b, hd, LinearMap.toMatrix_id, Matrix.transpose_one]

private def gradeMap : G →+*ᵍ G where
  toRingHom := e.toRingHom
  map_mem hx := (h _ _).2 hx

private theorem gradeMap_irrelevant : irrelevant G ≤ (irrelevant G).map (gradeMap G e h) := by
  apply toIdeal_le_toIdeal_iff.mp
  rw [HomogeneousIdeal.toIdeal_map, HomogeneousIdeal.toIdeal_irrelevant_le]
  intro n hn z hz
  have hz' : e.symm z ∈ G n := (h n _).mp (by rwa [e.apply_symm_apply])
  have hm := Ideal.mem_map_of_mem (gradeMap G e h : A →+* A)
    (HomogeneousIdeal.mem_irrelevant_of_mem G hn hz')
  change e (e.symm z) ∈ _ at hm
  rwa [e.apply_symm_apply] at hm

private theorem basis_square :
    (gradeMap G e h).comp (actualCompleteSectionCoordinates G d b) =
      (actualCompleteSectionCoordinates G d b).comp
        (actualWeightedProjectiveMatrixGradedMap d (actualCompleteSectionMatrix G d b e h)) := by
  let f := actualCompleteSectionCoordinates G d b
  let m := actualCompleteSectionMatrix G d b e h
  have hX (i : ι) : f (X i) = (b i).val :=
    actualWeightedPolynomialSectionMap_X G (fun _ => d) (fun j => (b j).val)
      (fun j => (b j).property) i
  have hC (k : K) : f (C k) = algebraMap K A k := aeval_C _ _
  apply GradedRingHom.ext
  intro z
  have hh : e.toRingHom.comp (f : MvPolynomial ι K →+* A) =
      (f : MvPolynomial ι K →+* A).comp (actualProjectiveMatrixSubstitution m).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro k
      change e (f (C k)) = f (actualProjectiveMatrixSubstitution m (C k))
      rw [actualProjectiveMatrixSubstitution_C, hC, e.commutes]
    · intro i
      change e (f (X i)) = f (actualProjectiveMatrixSubstitution m (X i))
      rw [actualProjectiveMatrixSubstitution_X]
      change e (f (X i)) = f (∑ j, C (m i j) * X j)
      simp only [map_sum, map_mul, hX, hC]
      let t := (degreeEquiv G d e h) (b i)
      have hEntry (j : ι) : m i j = b.repr t j := by
        simp only [m, actualCompleteSectionMatrix, Matrix.transpose_apply,
          LinearMap.toMatrix_apply, LinearEquiv.coe_coe, t]
      have hSum := congrArg (fun u : G d => u.val) (b.sum_repr t)
      simp only [hEntry]
      change (t : A) = _
      simpa only [Submodule.coe_sum, Submodule.coe_smul, Algebra.smul_def] using hSum.symm
  exact DFunLike.congr_fun hh z

set_option maxHeartbeats 1400000 in
-- The generic chart comparison uses the actual section normalization on both paths.
/-- The action of the original graded ring automorphism on its section Proj
is the actual ambient weighted projective matrix action on the complete linear system. -/
theorem actualCompleteSectionMatrix_equivariance
    (i : Proj G ⟶ Proj P)
    (hi : ActualProjChartReadout (actualCompleteSectionCoordinates G d b) i)
    {κ : Type} (s : κ → MvPolynomial ι K) (hs : ∀ j, s j ∈ P d) (hd : 0 < d)
    (hCover : ∀ x : Proj G, ∃ j,
      x ∈ Proj.basicOpen G (actualCompleteSectionCoordinates G d b (s j))) :
    let M := actualCompleteSectionMatrix G d b e h
    let N := actualCompleteSectionInverseMatrix G d b e h
    let u := actualWeightedProjectiveMatrixIso d M N
      (actualCompleteSectionMatrix_mul_inverse G d b e h)
      (actualCompleteSectionInverseMatrix_mul_matrix G d b e h)
    (projectiveIsoOfDegreeAgreement e.toRingEquiv h).inv ≫ i = i ≫ u.hom := by
  dsimp only
  obtain ⟨hu, he⟩ := actualWeightedProjectiveMatrixIso_hom_eq_ProjMap d
    (actualCompleteSectionMatrix G d b e h) (actualCompleteSectionInverseMatrix G d b e h)
    (actualCompleteSectionMatrix_mul_inverse G d b e h)
    (actualCompleteSectionInverseMatrix_mul_matrix G d b e h)
  have hMap : (projectiveIsoOfDegreeAgreement e.toRingEquiv h).inv =
      Proj.map (gradeMap G e h) (gradeMap_irrelevant G e h) := rfl
  rw [hMap, he]
  exact actualProjChartReadout_equivariance i hi _ _ hu (gradeMap_irrelevant G e h)
    (basis_square G d b e h) (fun _ => d) s hs (fun _ => hd) hCover

end WP.AlgebraicGeometry.MarkedCurves
