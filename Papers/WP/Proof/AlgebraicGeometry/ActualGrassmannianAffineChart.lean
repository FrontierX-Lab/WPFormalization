import Papers.WP.Proof.AlgebraicGeometry.ActualGrassmannianSplitChart
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! The polynomial coordinate ring represents an actual split chart of the quotient Grassmannian. -/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory

namespace WP.AlgebraicGeometry

/-- The coordinate ring of the chart with the first block chosen as the quotient basis. -/
abbrev actualGrassmannianChartRing (R : Type) [CommRing R] (r s : ℕ) :=
  MvPolynomial (Fin r × Fin s) R

private abbrev testModule (S : Type) (r s : ℕ) := (Fin r → S) × (Fin s → S)

private def splitSubmoduleEquiv (S : Type) [CommRing S] (r s : ℕ) :
    {N : Submodule S (testModule S r s) // actualGrassmannianSplitCondition N} ≃
      {N : Module.Grassmannian S (testModule S r s) r //
        actualGrassmannianSplitCondition N.toSubmodule} where
  toFun N := by
    let e := LinearEquiv.ofBijective
      (N.val.mkQ.comp (LinearMap.inl S (Fin r → S) (Fin s → S))) N.property
    refine ⟨⟨N.val, Module.Finite.equiv e, Module.Projective.of_equiv e, fun p => ?_⟩, N.property⟩
    have h01 : (0 : S) ≠ 1 := fun h =>
      p.isPrime.ne_top ((Ideal.eq_top_iff_one p.asIdeal).mpr (h ▸ p.asIdeal.zero_mem))
    let _ : Nontrivial S := ⟨⟨0, 1, h01⟩⟩
    rw [← Module.rankAtStalk_eq_of_equiv e, Module.rankAtStalk_eq_finrank_of_free]
    simp
  invFun N := ⟨N.val.toSubmodule, N.property⟩
  left_inv N := by cases N; rfl
  right_inv N := by
    apply Subtype.ext
    apply Module.Grassmannian.ext
    rfl

private def matrixPointEquiv {R S : Type} [CommRing R] [CommRing S] [Algebra R S] {r s : ℕ} :
    (actualGrassmannianChartRing R r s →ₐ[R] S) ≃ Matrix (Fin r) (Fin s) S where
  toFun h i j := h (MvPolynomial.X (i, j))
  invFun M := MvPolynomial.aeval (fun ij : Fin r × Fin s => M ij.1 ij.2)
  left_inv h := by
    apply MvPolynomial.algHom_ext
    rintro ⟨i, j⟩
    exact MvPolynomial.aeval_X _ _
  right_inv M := by
    ext i j
    exact MvPolynomial.aeval_X _ _

/-- The affine scheme's points over the base are precisely the actual split Grassmannian
quotients of the two free coordinate blocks. -/
def actualGrassmannianChartPoints {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    (r s : ℕ) :
    {f : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of (actualGrassmannianChartRing R r s)) //
      f ≫ Spec.algebraMap R (actualGrassmannianChartRing R r s) = Spec.algebraMap R S} ≃
      {N : Module.Grassmannian S (testModule S r s) r //
        actualGrassmannianSplitCondition N.toSubmodule} :=
  Spec.homEquivAlgHom.trans (matrixPointEquiv.trans (Matrix.toLin'.toEquiv.trans
    (actualGrassmannianSplitSubmodules.trans (splitSubmoduleEquiv S r s))))

/-- The actual Grassmannian coordinate chart is smooth over the coefficient ring. -/
theorem actualGrassmannianChart_smooth (R : Type) [CommRing R] (r s : ℕ) :
    Smooth (Spec.algebraMap R (actualGrassmannianChartRing R r s)) := by
  have h : RingHom.IsStandardSmooth (algebraMap R (actualGrassmannianChartRing R r s)) :=
    RingHom.isStandardSmooth_algebraMap.mpr inferInstance
  exact (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr h.smooth

end WP.AlgebraicGeometry
