import Papers.WP.Proof.AlgebraicGeometry.ActualWeightedProjectiveMatrixScalar
import Papers.WP.Proof.AlgebraicGeometry.ActualWeightedProjectiveScalarTower

/-! Matrices act naturally on the literal Cartesian projective schemes. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open WP.AlgebraicGeometry

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K D T ι : Type} [CommRing K] [CommRing D] [CommRing T]
    [Algebra K D] [Algebra K T] [Fintype ι] [DecidableEq ι] (d : ℕ)

private abbrev G (R : Type) [CommRing R] := weightedHomogeneousSubmodule R (fun _ : ι => d)
local instance constantWeightedProjectiveMatrixGrading (R : Type) [CommRing R] :
    GradedAlgebra (G (ι := ι) d R) :=
  weightedGradedAlgebra _ _

private abbrev π (R : Type) [CommRing R] :=
  gradedProjToCoefficients (G (ι := ι) d R)
private abbrev P (R : Type) [CommRing R] [Algebra K R] :=
  pullback (Spec.algebraMap K R) (π (ι := ι) d K)
private abbrev E (R : Type) [CommRing R] [Algebra K R] :=
  actualWeightedProjectiveCartesianModel (R := K) (S := R) (fun _ : ι => d)

/-- The actual weighted matrix action on the literal Cartesian projective space. -/
def actualConstantWeightedProjectiveMatrixIso (M N : Matrix ι ι D)
    (hMN : M * N = 1) (hNM : N * M = 1) :
    P (K := K) (ι := ι) d D ≅ P (K := K) (ι := ι) d D :=
  (E (K := K) (ι := ι) d D).symm ≪≫ actualWeightedProjectiveMatrixIso d M N hMN hNM ≪≫
    E (K := K) (ι := ι) d D

/-- The actual Cartesian action preserves the original affine parameter projection. -/
theorem actualConstantWeightedProjectiveMatrixIso_over (M N : Matrix ι ι D)
    (hMN : M * N = 1) (hNM : N * M = 1) :
    (actualConstantWeightedProjectiveMatrixIso (K := K) d M N hMN hNM).hom ≫
        pullback.fst (Spec.algebraMap K D) (π (ι := ι) d K) =
      pullback.fst (Spec.algebraMap K D) (π (ι := ι) d K) := by
  change (E (K := K) (ι := ι) d D).inv ≫
      (actualWeightedProjectiveMatrixIso d M N hMN hNM).hom ≫
      (E (K := K) (ι := ι) d D).hom ≫ _ = _
  rw [actualWeightedProjectiveCartesianModel_hom_fst, actualWeightedProjectiveMatrixIso_over,
    ← actualWeightedProjectiveCartesianModel_hom_fst (R := K) (S := D) (fun _ : ι => d),
    Iso.inv_hom_id_assoc]

/-- Matrix inversion over the actual scalar test is entrywise coefficient change. -/
theorem actualProjectiveMatrix_mul_eq_one_of_ringHom (x : D →+* T)
    (M N : Matrix ι ι D) (h : M * N = 1) : M.map x * N.map x = 1 := by
  rw [← Matrix.map_mul, h]
  exact Matrix.map_one x (map_zero _) (map_one _)

set_option maxHeartbeats 1100000 in
-- The Cartesian comparison only checks the two projections of the original pullback.
/-- Evaluation of the universal weighted matrix agrees with the actual scalar test. -/
theorem actualConstantWeightedProjectiveMatrixIso_natural (x : D →ₐ[K] T)
    (M N : Matrix ι ι D) (hMN : M * N = 1) (hNM : N * M = 1) :
    let v := actualConstantWeightedProjectiveMatrixIso (K := K) d
      (M.map x) (N.map x) (actualProjectiveMatrix_mul_eq_one_of_ringHom x.toRingHom M N hMN)
      (actualProjectiveMatrix_mul_eq_one_of_ringHom x.toRingHom N M hNM)
    let u := actualConstantWeightedProjectiveMatrixIso (K := K) d M N hMN hNM
    let t := actualConstantSchemeTestMorphism (π (ι := ι) d K) x
    v.hom ≫ t = t ≫ u.hom := by
  let : Algebra D T := x.toRingHom.toAlgebra
  let e := E (K := K) (ι := ι) d D
  let e' := E (K := K) (ι := ι) d T
  let φ := actualWeightedProjectiveScalarMap D T (fun _ : ι => d)
  let t := actualConstantSchemeTestMorphism (π (ι := ι) d K) x
  let m := actualWeightedProjectiveMatrixIso d M N hMN hNM
  let m' := actualWeightedProjectiveMatrixIso d (M.map x) (N.map x)
    (actualProjectiveMatrix_mul_eq_one_of_ringHom x.toRingHom M N hMN)
    (actualProjectiveMatrix_mul_eq_one_of_ringHom x.toRingHom N M hNM)
  have h : e'.hom ≫ t = φ ≫ e.hom :=
    actualWeightedProjectiveCartesianModel_natural (fun _ : ι => d) x
  have hinv : e'.inv ≫ φ = t ≫ e.inv := by
    apply (cancel_mono e.hom).mp
    rw [Category.assoc, ← h, Iso.inv_hom_id_assoc, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]
  have hM : m'.hom ≫ φ = φ ≫ m.hom :=
    actualWeightedProjectiveMatrixIso_scalar d M N hMN hNM
  change (e'.inv ≫ m'.hom ≫ e'.hom) ≫ t = t ≫ e.inv ≫ m.hom ≫ e.hom
  calc
    (e'.inv ≫ m'.hom ≫ e'.hom) ≫ t =
      e'.inv ≫ m'.hom ≫ (e'.hom ≫ t) := by simp only [Category.assoc]
    _ = e'.inv ≫ (m'.hom ≫ φ) ≫ e.hom := by rw [h, Category.assoc]
    _ = (e'.inv ≫ φ) ≫ m.hom ≫ e.hom := by rw [hM]; simp only [Category.assoc]
    _ = t ≫ e.inv ≫ m.hom ≫ e.hom := by rw [hinv, Category.assoc]

end WP.AlgebraicGeometry.MarkedCurves
