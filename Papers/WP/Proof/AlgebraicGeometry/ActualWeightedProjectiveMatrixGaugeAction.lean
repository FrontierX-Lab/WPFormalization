import Papers.WP.Proof.AlgebraicGeometry.ActualProjCommonWeightScalar
import Papers.WP.Proof.AlgebraicGeometry.ActualWeightedProjectiveMatrixAction
import Papers.WP.Proof.AlgebraicGeometry.ActualWeightedPolynomialRayScale
import Papers.WP.Proof.AlgebraicGeometry.ActualWeightedProjectiveVariableCover

/-! A projective matrix is independent of the chosen unit normalization. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory HomogeneousIdeal MvPolynomial

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R ι : Type} [CommRing R] [Fintype ι] [DecidableEq ι] (d : ℕ)

private abbrev W := weightedHomogeneousSubmodule R (fun _ : ι => d)
local notation "G" => W (R := R) (ι := ι) d
local instance weightedProjectiveMatrixGaugeActionGrading :
    GradedAlgebra G :=
  weightedGradedAlgebra _ _

private theorem scalar_form (u : R) (i : ι) :
    actualProjectiveMatrixLinearForm (u • (1 : Matrix ι ι R)) i = C u * X i := by
  simp [actualProjectiveMatrixLinearForm, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    apply_ite, ite_mul]

/-- The scalar matrix acts on every original homogeneous polynomial by its degree. -/
private theorem scalar_polynomial (hd : 0 < d) (u : Rˣ) (k : ℕ) (z : MvPolynomial ι R)
    (hz : z ∈ G (k • d)) :
    actualWeightedProjectiveMatrixGradedMap d ((u : R) • (1 : Matrix ι ι R)) z =
      (C (u : R)) ^ k * z := by
  change aeval (actualProjectiveMatrixLinearForm ((u : R) • (1 : Matrix ι ι R))) z = _
  have hF : actualProjectiveMatrixLinearForm ((u : R) • (1 : Matrix ι ι R)) =
      fun i => C (u : R) * X i := funext (scalar_form (u : R))
  rw [hF, actualWeightedPolynomial_aeval_scale hd k X (C (u : R)) hz, aeval_X_left]
  rfl

omit [Fintype ι] [DecidableEq ι] in
private theorem proj_of_scalar_polynomial (hd : 0 < d) (f : G →+*ᵍ G)
    (u : (MvPolynomial ι R)ˣ)
    (h : irrelevant G ≤ (irrelevant G).map f)
    (hs : ∀ k (z : MvPolynomial ι R), z ∈ G (k • d) →
      f z = (u : MvPolynomial ι R) ^ k * z) :
    Proj.map f h = 𝟙 (Proj G) := by
  let s : ι → MvPolynomial ι R := X
  have hDegree (i : ι) : s i ∈ G d := isWeightedHomogeneous_X R (fun _ : ι => d) i
  have hCover (x : Proj G) : ∃ i, x ∈ Proj.basicOpen G (s i) :=
    actualWeightedProjective_variableCover d hd x
  exact actualProjMap_eq_id_of_commonWeightScalar f u hs hd h s hDegree hCover

private theorem scale_inverse (u : Rˣ) :
    ((u : R) • (1 : Matrix ι ι R)) * ((↑u⁻¹ : R) • (1 : Matrix ι ι R)) = 1 := by
  rw [Matrix.smul_mul, Matrix.mul_smul, one_mul, smul_smul, Units.mul_inv, one_smul]

omit [Fintype ι] [DecidableEq ι] in
private theorem proj_map_congr {f g : G →+*ᵍ G} (hf : irrelevant G ≤ (irrelevant G).map f)
    (hg : irrelevant G ≤ (irrelevant G).map g) (h : f = g) :
    Proj.map f hf = Proj.map g hg := by
  subst g
  rfl

/-- On the same original projective scheme, a unit-normalized matrix acts
by exactly the same scheme morphism as the original matrix. -/
theorem actualWeightedProjectiveMatrixIso_gauge_hom (hd : 0 < d) (u : Rˣ)
    (M N N' : Matrix ι ι R) (hMN : M * N = 1) (hNM : N * M = 1)
    (hMN' : ((u : R) • M) * N' = 1) (hNM' : N' * ((u : R) • M) = 1) :
    (actualWeightedProjectiveMatrixIso d ((u : R) • M) N' hMN' hNM').hom =
      (actualWeightedProjectiveMatrixIso d M N hMN hNM).hom := by
  let C₀ : Matrix ι ι R := (u : R) • 1
  let C₁ : Matrix ι ι R := (↑u⁻¹ : R) • 1
  have hc₀ : C₀ * C₁ = 1 := scale_inverse u
  have hc₁ : C₁ * C₀ = 1 := by simpa only [inv_inv] using scale_inverse (ι := ι) u⁻¹
  obtain ⟨hM, eM⟩ := actualWeightedProjectiveMatrixIso_hom_eq_ProjMap d M N hMN hNM
  obtain ⟨hM', eM'⟩ := actualWeightedProjectiveMatrixIso_hom_eq_ProjMap d
    ((u : R) • M) N' hMN' hNM'
  obtain ⟨hC, _⟩ := actualWeightedProjectiveMatrixIso_hom_eq_ProjMap d C₀ C₁ hc₀ hc₁
  let m := actualWeightedProjectiveMatrixGradedMap d M
  let v := actualWeightedProjectiveMatrixGradedMap d C₀
  let m' := actualWeightedProjectiveMatrixGradedMap d ((u : R) • M)
  have hAlg : v.comp m = m' := by
    apply GradedRingHom.ext
    intro z
    have h₀ := actualProjectiveMatrixSubstitution_mul M C₀
    have hc : M * C₀ = (u : R) • M := by
      change M * ((u : R) • 1) = _
      rw [Matrix.mul_smul, mul_one]
    rw [hc] at h₀
    exact DFunLike.congr_fun h₀ z
  let c : (MvPolynomial ι R)ˣ := Units.map (C : R →+* MvPolynomial ι R) u
  have hv (k : ℕ) (z : MvPolynomial ι R) (hz : z ∈ G (k • d)) :
      v z = (c : MvPolynomial ι R) ^ k * z := by
    change actualWeightedProjectiveMatrixGradedMap d ((u : R) • (1 : Matrix ι ι R)) z =
      (C (u : R)) ^ k * z
    exact scalar_polynomial d hd u k z hz
  have hvProj : Proj.map v hC = 𝟙 (Proj G) := proj_of_scalar_polynomial d hd v c hC hv
  rw [eM', eM]
  calc
    Proj.map m' hM' = Proj.map (v.comp m) (irrelevant_le_map_comp hM hC) :=
      proj_map_congr d hM' (irrelevant_le_map_comp hM hC) hAlg.symm
    _ = Proj.map v hC ≫ Proj.map m hM := Proj.map_comp m v hM hC
    _ = Proj.map m hM := by rw [hvProj, Category.id_comp]

end WP.AlgebraicGeometry.MarkedCurves
