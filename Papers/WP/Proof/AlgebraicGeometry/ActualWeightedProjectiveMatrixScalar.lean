import Papers.WP.Proof.AlgebraicGeometry.ActualWeightedProjectiveMatrixAction
import Papers.WP.Proof.AlgebraicGeometry.ActualWeightedProjectiveScalarChange

/-! Scalar naturality of the same projective matrix action. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory HomogeneousIdeal MvPolynomial

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R S ι : Type} [CommRing R] [CommRing S] [Algebra R S]
    [Fintype ι] [DecidableEq ι]

private abbrev GR (d : ℕ) := weightedHomogeneousSubmodule R (fun _ : ι => d)
private abbrev GS (d : ℕ) := weightedHomogeneousSubmodule S (fun _ : ι => d)
local instance weightedProjectiveMatrixScalarSourceGrading (d : ℕ) :
    GradedAlgebra (GR (R := R) (ι := ι) d) :=
  weightedGradedAlgebra _ _
local instance weightedProjectiveMatrixScalarTargetGrading (d : ℕ) :
    GradedAlgebra (GS (S := S) (ι := ι) d) :=
  weightedGradedAlgebra _ _

omit [Algebra R S] [Fintype ι] [DecidableEq ι] in
private theorem proj_map_congr (d : ℕ) {f g : GR (R := R) (ι := ι) d →+*ᵍ
    GS (S := S) (ι := ι) d} (hf : HomogeneousIdeal.irrelevant _ ≤
      (HomogeneousIdeal.irrelevant _).map f) (hg : HomogeneousIdeal.irrelevant _ ≤
      (HomogeneousIdeal.irrelevant _).map g) (h : f = g) :
    Proj.map f hf = Proj.map g hg := by
  subst g
  rfl

/-- The literal inverse equation is preserved by the original change of matrix coefficients. -/
theorem actualProjectiveMatrix_scalar_mul_eq_one (M N : Matrix ι ι R) (h : M * N = 1) :
    M.map (algebraMap R S) * N.map (algebraMap R S) = 1 := by
  rw [← Matrix.map_mul, h]
  exact Matrix.map_one (algebraMap R S) (map_zero _) (map_one _)

/-- The actual scheme action of a weighted matrix commutes with its Cartesian scalar map. -/
theorem actualWeightedProjectiveMatrixIso_scalar (d : ℕ) (M N : Matrix ι ι R)
    (hMN : M * N = 1) (hNM : N * M = 1) :
    let f := algebraMap R S
    let e := actualWeightedProjectiveMatrixIso d M N hMN hNM
    let e' := actualWeightedProjectiveMatrixIso d (M.map f) (N.map f)
      (actualProjectiveMatrix_scalar_mul_eq_one M N hMN)
      (actualProjectiveMatrix_scalar_mul_eq_one N M hNM)
    let s := actualWeightedProjectiveScalarMap R S (fun _ : ι => d)
    e'.hom ≫ s = s ≫ e.hom := by
  dsimp only
  let f := algebraMap R S
  let w := fun _ : ι => d
  let c := actualWeightedProjectiveGradedCoefficients R S w
  let m := actualWeightedProjectiveMatrixGradedMap d M
  let m' := actualWeightedProjectiveMatrixGradedMap d (M.map f)
  obtain ⟨hc, hec⟩ := actualWeightedProjectiveScalarMap_eq_ProjMap R S w
  obtain ⟨hm, hem⟩ := actualWeightedProjectiveMatrixIso_hom_eq_ProjMap d M N hMN hNM
  obtain ⟨hm', hem'⟩ := actualWeightedProjectiveMatrixIso_hom_eq_ProjMap d
    (M.map f) (N.map f) (actualProjectiveMatrix_scalar_mul_eq_one M N hMN)
    (actualProjectiveMatrix_scalar_mul_eq_one N M hNM)
  have hcomm : m'.comp c = c.comp m := by
    apply GradedRingHom.ext
    intro x
    exact (DFunLike.congr_fun (actualProjectiveMatrixSubstitution_map f M) x).symm
  change _ ≫ actualWeightedProjectiveScalarMap R S w =
    actualWeightedProjectiveScalarMap R S w ≫ _
  rw [hem', hec, hem, ← Proj.map_comp, ← Proj.map_comp]
  exact proj_map_congr d (HomogeneousIdeal.irrelevant_le_map_comp hc hm')
    (HomogeneousIdeal.irrelevant_le_map_comp hm hc) hcomm

end WP.AlgebraicGeometry.MarkedCurves
