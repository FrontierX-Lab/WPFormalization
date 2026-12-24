import Papers.WP.Proof.AlgebraicGeometry.ActualProjectiveMatrixPolynomial
import Papers.WP.Proof.AlgebraicGeometry.ActualWeightedPolynomialSectionMap
import Papers.WP.Proof.AlgebraicGeometry.GradedProjScalarPullback

/-! Invertible matrices act on the actual projective scheme of the weighted coordinate ring. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory HomogeneousIdeal MvPolynomial
open WP.AlgebraicGeometry

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R ι : Type} [CommRing R] [Fintype ι] [DecidableEq ι] (d : ℕ)

private abbrev G := weightedHomogeneousSubmodule R (fun _ : ι => d)
local instance weightedProjectiveMatrixActionGrading : GradedAlgebra (G (R := R) (ι := ι) d) :=
  weightedGradedAlgebra _ _
local notation "W" => G (R := R) (ι := ι) d

private def substitution (M : Matrix ι ι R) : W →+*ᵍ W :=
  actualWeightedPolynomialSectionMap W (fun _ => d) (actualProjectiveMatrixLinearForm M)
    (actualProjectiveMatrixLinearForm_mem d M)

/-- The actual graded polynomial arrow underlying the projective matrix action. -/
abbrev actualWeightedProjectiveMatrixGradedMap (M : Matrix ι ι R) : W →+*ᵍ W :=
  substitution d M

omit [DecidableEq ι] in
/-- Every original coordinate is sent to its literal matrix linear form. -/
theorem actualWeightedProjectiveMatrixGradedMap_X (M : Matrix ι ι R) (i : ι) :
    actualWeightedProjectiveMatrixGradedMap d M (X i) = actualProjectiveMatrixLinearForm M i :=
  actualWeightedPolynomialSectionMap_X W (fun _ => d) (actualProjectiveMatrixLinearForm M)
    (actualProjectiveMatrixLinearForm_mem d M) i

private theorem substitution_comp (M N : Matrix ι ι R) (h : M * N = 1) :
    (substitution d N).comp (substitution d M) = .id W := by
  apply GradedRingHom.ext
  intro a
  have h₀ := actualProjectiveMatrixSubstitution_mul M N
  rw [h, actualProjectiveMatrixSubstitution_one] at h₀
  exact DFunLike.congr_fun h₀ a

private theorem substitution_irrelevant (M N : Matrix ι ι R) (h : N * M = 1) :
    HomogeneousIdeal.irrelevant W ≤ (HomogeneousIdeal.irrelevant W).map
      (substitution d M) := by
  apply toIdeal_le_toIdeal_iff.mp
  rw [HomogeneousIdeal.toIdeal_map, HomogeneousIdeal.toIdeal_irrelevant_le]
  intro n hn a ha
  have hN := HomogeneousIdeal.mem_irrelevant_of_mem W hn ((substitution d N).2 ha)
  let f : MvPolynomial ι R →+* MvPolynomial ι R := substitution d M
  have hEval := Ideal.mem_map_of_mem f hN
  have hh := DFunLike.congr_fun (substitution_comp d N M h) a
  change substitution d M (substitution d N a) = a at hh
  exact hh ▸ hEval

omit [Fintype ι] [DecidableEq ι] in
private theorem map_eq_id {f : W →+*ᵍ W}
    (hf : HomogeneousIdeal.irrelevant W ≤ (HomogeneousIdeal.irrelevant W).map f)
    (h : f = .id W) : Proj.map f hf = 𝟙 _ := by
  subst f
  exact Proj.map_id

/-- The original projective action with its literal inverse matrix. -/
def actualWeightedProjectiveMatrixIso (M N : Matrix ι ι R)
    (hMN : M * N = 1) (hNM : N * M = 1) :
    Proj W ≅ Proj W where
  hom := Proj.map (substitution d M) (substitution_irrelevant d M N hNM)
  inv := Proj.map (substitution d N) (substitution_irrelevant d N M hMN)
  hom_inv_id := by
    rw [← Proj.map_comp]
    exact map_eq_id d _ (substitution_comp d N M hNM)
  inv_hom_id := by
    rw [← Proj.map_comp]
    exact map_eq_id d _ (substitution_comp d M N hMN)

/-- Read the original forward projective arrow as the Proj map of its same matrix substitution. -/
theorem actualWeightedProjectiveMatrixIso_hom_eq_ProjMap (M N : Matrix ι ι R)
    (hMN : M * N = 1) (hNM : N * M = 1) :
    ∃ h : HomogeneousIdeal.irrelevant W ≤
        (HomogeneousIdeal.irrelevant W).map (actualWeightedProjectiveMatrixGradedMap d M),
      (actualWeightedProjectiveMatrixIso d M N hMN hNM).hom =
        Proj.map (actualWeightedProjectiveMatrixGradedMap d M) h :=
  ⟨substitution_irrelevant d M N hNM, rfl⟩

/-- Equality of the two literal matrices identifies the original projective actions. -/
theorem actualWeightedProjectiveMatrixIso_congr {M N M' N' : Matrix ι ι R}
    (hMN : M * N = 1) (hNM : N * M = 1)
    (hMN' : M' * N' = 1) (hNM' : N' * M' = 1) (hM : M = M') (hN : N = N') :
    actualWeightedProjectiveMatrixIso d M N hMN hNM =
      actualWeightedProjectiveMatrixIso d M' N' hMN' hNM' := by
  subst M'
  subst N'
  rfl

/-- A matrix action commutes with the literal coefficient structure morphism. -/
theorem actualWeightedProjectiveMatrixIso_over (M N : Matrix ι ι R)
    (hMN : M * N = 1) (hNM : N * M = 1) :
    (actualWeightedProjectiveMatrixIso d M N hMN hNM).hom ≫ gradedProjToCoefficients W =
      gradedProjToCoefficients W := by
  unfold gradedProjToCoefficients
  rw [← Category.assoc, actualWeightedProjectiveMatrixIso, proj_map_toSpecZero, Category.assoc,
    ← Spec.map_comp]
  have h : CommRingCat.ofHom (algebraMap R (W 0)) ≫
      CommRingCat.ofHom (mapGradedDegreeZero (substitution d M)) =
        CommRingCat.ofHom (algebraMap R (W 0)) := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    apply Subtype.ext
    exact actualProjectiveMatrixSubstitution_C M a
  rw [h]

end WP.AlgebraicGeometry.MarkedCurves
