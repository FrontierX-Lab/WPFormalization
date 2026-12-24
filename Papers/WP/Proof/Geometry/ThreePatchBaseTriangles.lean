import Papers.WP.Proof.Geometry.ThreePatchBaseCover

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Polynomial AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped WP.Geometry.NonzeroProjectiveLine WP.Geometry.ThreePatchBase
namespace WP.Geometry.ThreePatchBase
open ProjectiveNodeComponents ProjectiveLineSpecialPoints
variable (K : Type) [Field K]

/-- The actual common thrice-punctured affine presentation, unchanged from the parent. -/
abbrev Common := Spec (CommRingCat.of (SmoothBaseP1.BaseRing K))

def commonToLine : Common K ⟶ projectiveLine K :=
  Spec.map (CommRingCat.ofHom (SmoothBaseP1.parameterMap K)) ≫
    NonzeroProjectiveLine.linePolynomialChart K false

scoped instance commonToAffine_open : IsOpenImmersion
    (Spec.map (CommRingCat.ofHom (SmoothBaseP1.parameterMap K))) :=
  IsOpenImmersion.of_isLocalization (R := Polynomial K) (S := SmoothBaseP1.BaseRing K)
    (X * (X - 1))

scoped instance commonToLine_open : IsOpenImmersion (commonToLine K) := by
  dsimp only [commonToLine]
  infer_instance
open scoped WP.Geometry.ThreePatchBase

/-- The common localization really has range D(T(T−1)), on the entire affine scheme. -/
theorem commonToAffine_range :
    (Spec.map (CommRingCat.ofHom (SmoothBaseP1.parameterMap K))).opensRange =
      SmoothBaseP1.smoothOpen K := by
  apply TopologicalSpace.Opens.ext
  exact PrimeSpectrum.localization_away_comap_range (SmoothBaseP1.BaseRing K)
    (X * (X - 1) : Polynomial K)

/-- Inversion of a genuine base unit evaluates the original Laurent overlap. -/
def inverseLaurentEvaluation : LaurentPolynomial K →+* SmoothBaseP1.BaseRing K :=
  LaurentPolynomial.eval₂ (SmoothParameterChanges.coefficientMap K)
    (SmoothBaseP1.parameterUnit K)⁻¹

theorem inverseLaurent_primary : (inverseLaurentEvaluation K).comp
    (NonzeroProjectiveLine.lineLaurentPolynomial K false) = SmoothBaseP1.parameterMap K := by
  apply Polynomial.ringHom_ext'
  · apply RingHom.ext
    intro c
    change inverseLaurentEvaluation K (NonzeroProjectiveLine.lineLaurentPolynomial K false
      (C c)) = SmoothBaseP1.parameterMap K (C c)
    rw [RelativeP1.originalOverlap_C]
    exact LaurentPolynomial.eval₂_C _ _ c
  · change inverseLaurentEvaluation K (NonzeroProjectiveLine.lineLaurentPolynomial K false X) =
      SmoothBaseP1.parameterMap K X
    rw [RelativeP1.originalOverlap_X]
    change LaurentPolynomial.eval₂ _ _ (LaurentPolynomial.T (-1)) = _
    rw [LaurentPolynomial.eval₂_T, zpow_neg_one, inv_inv]
    exact SmoothBaseP1.parameterUnit_val K

theorem inverseLaurent_infinity : (inverseLaurentEvaluation K).comp
    (NonzeroProjectiveLine.lineLaurentPolynomial K true) =
      SmoothParameterChanges.specialization K 1 := by
  apply Polynomial.ringHom_ext'
  · apply RingHom.ext
    intro c
    change inverseLaurentEvaluation K (NonzeroProjectiveLine.lineLaurentPolynomial K true
      (C c)) = SmoothParameterChanges.specialization K 1 (C c)
    rw [RelativeP1.originalOverlap_C, SmoothParameterChanges.specialization_C]
    exact LaurentPolynomial.eval₂_C _ _ c
  · change inverseLaurentEvaluation K (NonzeroProjectiveLine.lineLaurentPolynomial K true X) =
      SmoothParameterChanges.specialization K 1 X
    rw [RelativeP1.originalOverlap_X, SmoothParameterChanges.specialization_X]
    change LaurentPolynomial.eval₂ _ _ (LaurentPolynomial.T 1) = _
    rw [LaurentPolynomial.eval₂_T, zpow_one]
    rfl

/-- Coordinate inversion commutes on the WHOLE common affine scheme. -/
theorem inversion_triangle :
    Spec.map (CommRingCat.ofHom (SmoothParameterChanges.specialization K 1)) ≫
      NonzeroProjectiveLine.linePolynomialChart K true = commonToLine K := by
  have h := congrArg (fun f : Spec (CommRingCat.of (LaurentPolynomial K)) ⟶
      projectiveLine K => Spec.map (CommRingCat.ofHom (inverseLaurentEvaluation K)) ≫ f)
    (NonzeroProjectiveLine.lineLaurent_square K)
  simp only [← Category.assoc, ← Spec.map_comp] at h
  change Spec.map (CommRingCat.ofHom ((inverseLaurentEvaluation K).comp
    (NonzeroProjectiveLine.lineLaurentPolynomial K false))) ≫ _ =
      Spec.map (CommRingCat.ofHom ((inverseLaurentEvaluation K).comp
        (NonzeroProjectiveLine.lineLaurentPolynomial K true))) ≫ _ at h
  rw [inverseLaurent_primary, inverseLaurent_infinity] at h
  exact h.symm

theorem reflection_specialization : (SmoothParameterChanges.specialization K 2).comp
    (P1AffineSymmetries.polynomialReflection K).toRingHom = SmoothBaseP1.parameterMap K := by
  apply Polynomial.ringHom_ext'
  · apply RingHom.ext
    intro c
    change SmoothParameterChanges.specialization K 2
      (P1AffineSymmetries.polynomialReflection K (C c)) = _
    simp only [P1AffineSymmetries.polynomialReflection, Polynomial.aeval_C]
    change SmoothParameterChanges.specialization K 2 (C c) = SmoothBaseP1.parameterMap K (C c)
    exact SmoothParameterChanges.specialization_C K 2 c
  · change SmoothParameterChanges.specialization K 2
      (P1AffineSymmetries.polynomialReflection K X) = _
    rw [P1AffineSymmetries.polynomialReflection, Polynomial.aeval_X, map_sub, map_one,
      SmoothParameterChanges.specialization_X]
    change 1 - (1 - SmoothBaseP1.parameter K) = SmoothBaseP1.parameter K
    ring

/-- The reflection coordinate change is likewise a whole-scheme triangle. -/
theorem reflection_triangle :
    Spec.map (CommRingCat.ofHom (SmoothParameterChanges.specialization K 2)) ≫
      lineChartEmbedding K ≫ P1AffineSymmetries.reflection K = commonToLine K := by
  rw [P1AffineSymmetries.primary_reflection, ← Category.assoc, ← Spec.map_comp]
  change Spec.map (CommRingCat.ofHom ((SmoothParameterChanges.specialization K 2).comp
    (P1AffineSymmetries.polynomialReflection K).toRingHom)) ≫ _ = _
  rw [reflection_specialization]
  rfl

/-- The original three ρᵢ commute with the three actual P¹ patches, on every scheme point. -/
@[reassoc] theorem common_triangle (i : Fin 3) :
    SmoothParameterChanges.toMarkedBase K i ≫ openPatch K i = commonToLine K := by
  fin_cases i
  · change SmoothParameterChanges.toMarkedBase K 0 ≫
      ProjectiveMarkedSmoothing.baseEmbedding K ≫
        NonzeroProjectiveLine.linePolynomialChart K false = _
    rw [← Category.assoc, SmoothParameterChanges.toMarkedBase_original,
      SmoothParameterChanges.specialization_zero]
    rfl
  · change SmoothParameterChanges.toMarkedBase K 1 ≫
      ProjectiveMarkedSmoothing.baseEmbedding K ≫
        NonzeroProjectiveLine.linePolynomialChart K true = _
    rw [← Category.assoc, SmoothParameterChanges.toMarkedBase_original]
    exact inversion_triangle K
  · change SmoothParameterChanges.toMarkedBase K 2 ≫
      ProjectiveMarkedSmoothing.baseEmbedding K ≫
        lineChartEmbedding K ≫ P1AffineSymmetries.reflection K = _
    rw [← Category.assoc, SmoothParameterChanges.toMarkedBase_original]
    exact reflection_triangle K

/-- The same triangles in the requested Spec K[T,(T−1)⁻¹] presentation. -/
@[reassoc] theorem affine_common_triangle (i : Fin 3) :
    Spec.map (CommRingCat.ofHom (SmoothParameterChanges.markedRingMap K i)) ≫
      patch K i = commonToLine K := by
  exact common_triangle K i

/-- The original ρᵢ are actual open immersions, proved from their whole-scheme triangles. -/
scoped instance commonToPatch_open (i : Fin 3) :
    IsOpenImmersion (SmoothParameterChanges.toMarkedBase K i) := by
  have : IsOpenImmersion (SmoothParameterChanges.toMarkedBase K i ≫ openPatch K i) := by
    rw [common_triangle]
    infer_instance
  exact IsOpenImmersion.of_comp _ (openPatch K i)

end WP.Geometry.ThreePatchBase
