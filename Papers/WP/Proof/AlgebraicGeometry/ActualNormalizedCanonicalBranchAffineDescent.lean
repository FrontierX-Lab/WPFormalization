import Papers.WP.Proof.AlgebraicGeometry.ActualNormalizedEtaleOriginalDerivative
import Papers.WP.Proof.AlgebraicGeometry.ActualFramedLineComparisonFaithfullyFlat

/-! Descend the exact actual étale branch comparison to the original
normalized affine coefficient ring and retain its fundamental values. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory KaehlerDifferential TensorProduct
open scoped TensorProduct
open WP.AlgebraicGeometry.UniversalSmoothing WP.Geometry.NodeAlgebra

namespace WP.AlgebraicGeometry.MarkedCurves

private def sourceTensorAssoc (A T B R S M : Type)
    [CommRing A] [CommRing T] [CommRing B] [CommRing R] [CommRing S]
    [Algebra A T] [Algebra A B] [Algebra A R] [Algebra A S]
    [Algebra T B] [Algebra B S] [Algebra R S]
    [IsScalarTower A T B] [IsScalarTower A B S] [IsScalarTower A R S]
    [AddCommGroup M] [Module A M] :
    S ⊗[R] (R ⊗[A] M) ≃ₗ[S] S ⊗[B] (B ⊗[T] (T ⊗[A] M)) :=
  AlgebraTensorModule.cancelBaseChange A R S S M ≪≫ₗ
    (AlgebraTensorModule.cancelBaseChange A B S S M).symm ≪≫ₗ
    AlgebraTensorModule.congr (LinearEquiv.refl S S)
      (AlgebraTensorModule.cancelBaseChange A T B B M).symm

variable (K A T : Type) [Field K] [CommRing A] [CommRing T] [Algebra K A] [Algebra A T]
  [Algebra.Etale A T] [Algebra (CoordinateRing K) T] [Algebra.Etale (CoordinateRing K) T]
  (r : Bool)

private abbrev W := actualEtaleNodePolynomialBranchRing K T r
private abbrev a :=
  let _ := actualEtaleNodePolynomialBranchAlgebra K T r
  algebraMap (Polynomial K) (W K T r) Polynomial.X

variable (R S : Type) [CommRing R] [IsDomain R] [CommRing S]
  [Algebra K R] [Algebra A R] [IsScalarTower K A R]
  [Algebra R S] [Algebra.Etale R S] [Module.FaithfullyFlat R S]
  [Algebra (W K T r) S] [Algebra.Etale (W K T r) S] [Algebra K S] [IsScalarTower K R S]

set_option maxRecDepth 2700 in
set_option maxHeartbeats 2300000 in
-- Descend the actual unit after comparing derivatives through the same literal affine inclusion.
omit [IsScalarTower K A R] in
/-- A pointwise étale comparison descends on a faithfully flat
normalized affine chart. The original regular conductor and all
original affine field derivatives retain their exact coefficients. -/
theorem exists_actualNormalizedCanonicalComparison_affineDescended
    (hTower : let _ := actualEtaleNodeGroundAlgebra K T; IsScalarTower K A T)
    (hAS : let _ := actualEtaleNodeBranchChartAlgebra K T r
      ∀ x : A, algebraMap R S (algebraMap A R x) =
        algebraMap (W K T r) S (algebraMap T (W K T r) (algebraMap A T x)))
    (hS : let _ := actualEtaleNodeBranchGroundAlgebra K T r; IsScalarTower K (W K T r) S)
    (L : ActualRelativeAffineCanonicalLine K A) (F : A ≃ₗ[A] L.coefficientModule)
    (G : R ≃ₗ[R] Ω[R⁄K]) (c : R) (hc : IsRegular c)
    (u : Sˣ) (hu : algebraMap R S c = (u : S) * algebraMap (W K T r) S (a K T r))
    (x₀ : A) (hx₀ : D K R (algebraMap A R x₀) ≠ 0) :
    ∃ E : R ⊗[A] L.coefficientModule ≃ₗ[R] Ω[R⁄K],
      ∀ x : A,
        E ((1 : R) ⊗ₜ[A] L.fundamental (D K A x)) = c • D K R (algebraMap A R x) := by
  let _ := actualEtaleNodeBranchChartAlgebra K T r
  let _ := actualEtaleNodeBranchGroundAlgebra K T r
  let _ := actualEtaleNodePolynomialBranchAlgebra K T r
  let _ := actualEtaleNodePolynomialBranch_etale K T r
  let B := W K T r
  let s := algebraMap B S (a K T r)
  have hs : IsRegular s :=
    actualRegularPrincipalEquation_algebraMap B _
      (actualRegularPrincipalEquation_algebraMap (Polynomial K) _
        (isRegular_iff_ne_zero'.mpr Polynomial.X_ne_zero) B) S
  let κ := tensorKaehlerEquivOfFormallyEtale K R S
  let alAT : Algebra A T := inferInstance
  let alAR : Algebra A R := inferInstance
  let alRS : Algebra R S := inferInstance
  let alTW := actualEtaleNodeBranchChartAlgebra K T r
  let alWS : Algebra (W K T r) S := inferInstance
  let alAW : Algebra A (W K T r) := ((algebraMap T B).comp (algebraMap A T)).toAlgebra
  let alAS : Algebra A S := ((algebraMap R S).comp (algebraMap A R)).toAlgebra
  let hATW := @IsScalarTower.of_algebraMap_eq A T (W K T r) _ _ _ alAT alTW alAW fun _ ↦ rfl
  let hAWS := @IsScalarTower.of_algebraMap_eq A (W K T r) S _ _ _ alAW alWS alAS hAS
  let hARS := @IsScalarTower.of_algebraMap_eq A R S _ _ _ alAR alRS alAS fun _ ↦ rfl
  let E₀ := @sourceTensorAssoc A T (W K T r) R S L.coefficientModule
    _ _ _ _ _ alAT alAW alAR alAS alTW alWS alRS hATW hAWS hARS _ _
  let E₁ := actualNormalizedEtaleLocalizedCanonicalIso K T r hTower L S hS
  let E₂ := actualPrincipalIdealHom_eval S s hs Ω[S⁄K]
  let E₃ : Ω[S⁄K] ≃ₗ[S] Ω[S⁄K] := LinearEquiv.smulOfUnit u
  let E := E₀ ≪≫ₗ E₁ ≪≫ₗ E₂ ≪≫ₗ E₃ ≪≫ₗ κ.symm
  let F₀ := (AlgebraTensorModule.rid A R R).symm ≪≫ₗ
    AlgebraTensorModule.congr (LinearEquiv.refl R R) F
  let p (x : A) := (1 : R) ⊗ₜ[A] L.fundamental (D K A x)
  let q (x : A) := c • D K R (algebraMap A R x)
  have hq : q x₀ ≠ 0 := by
    intro h
    apply hx₀
    apply G.symm.injective
    rw [G.symm.map_zero]
    have hh := congrArg G.symm h
    change G.symm (c • D K R (algebraMap A R x₀)) = G.symm 0 at hh
    rw [G.symm.map_smul, G.symm.map_zero, smul_eq_mul] at hh
    exact hc.left (hh.trans (mul_zero c).symm)
  apply exists_actualFramedLineComparison_of_faithfullyFlat_and_nonzero R S F₀ G p q x₀ hq E
  intro x
  apply κ.injective
  let z := L.fundamental (D K A x)
  have hP : E₀ ((1 : S) ⊗ₜ[R] p x) =
      (1 : S) ⊗ₜ[B] ((1 : B) ⊗ₜ[T] ((1 : T) ⊗ₜ[A] z)) := by
    change E₀ ((1 : S) ⊗ₜ[R] ((1 : R) ⊗ₜ[A] z)) = _
    simp only [E₀, sourceTensorAssoc, LinearEquiv.trans_apply, AlgebraTensorModule.congr_tmul,
      AlgebraTensorModule.cancelBaseChange_tmul, AlgebraTensorModule.cancelBaseChange_symm_tmul,
      LinearEquiv.refl_apply, one_smul]
    rfl
  have hD : E₂ (E₁ (E₀ ((1 : S) ⊗ₜ[R] p x))) =
      s • D K S (algebraMap R S (algebraMap A R x)) := by
    have hh := actualNormalizedEtaleLocalizedCanonicalIso_originalDerivation
      (K := K) (A := A) (T := T) r hTower L S hS x
    rw [hP, actualPrincipalIdealHom_eval_apply]
    rw [hAS x]
    exact hh
  have hκ : κ ((1 : S) ⊗ₜ[R] q x) =
      algebraMap R S c • D K S (algebraMap R S (algebraMap A R x)) := by
    have h0 := tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap K R S (algebraMap A R x)
    change κ ((1 : S) ⊗ₜ[R] (c • D K R (algebraMap A R x))) = _
    rw [← TensorProduct.smul_tmul]
    have hT : (c • (1 : S)) ⊗ₜ[R] (D K R (algebraMap A R x)) =
        algebraMap R S c • ((1 : S) ⊗ₜ[R] (D K R (algebraMap A R x))) := by
      rw [TensorProduct.smul_tmul', Algebra.smul_def]
      rfl
    rw [hT, κ.map_smul, ← h0, κ.apply_symm_apply]
  change κ (κ.symm (E₃ (E₂ (E₁ (E₀ ((1 : S) ⊗ₜ[R] p x)))))) = _
  rw [κ.apply_symm_apply, hD, hκ, hu]
  change (u : S) • s • D K S (algebraMap R S (algebraMap A R x)) =
    ((u : S) * s) • D K S (algebraMap R S (algebraMap A R x))
  rw [mul_smul]

end WP.AlgebraicGeometry.MarkedCurves
