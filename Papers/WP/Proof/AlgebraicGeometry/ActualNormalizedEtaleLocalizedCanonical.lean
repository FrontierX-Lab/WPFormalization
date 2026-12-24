import Papers.WP.Proof.AlgebraicGeometry.ActualNormalizedNodeCanonicalFundamental
import Papers.WP.Proof.AlgebraicGeometry.ActualPrincipalIdealHomScalarChange

/-! On any genuine affine étale refinement of an original normalized
branch, the canonical comparison has its literal conductor equation
and preserves the original fundamental differential. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory KaehlerDifferential TensorProduct
open scoped TensorProduct
open WP.AlgebraicGeometry.UniversalSmoothing WP.Geometry.NodeAlgebra

namespace WP.AlgebraicGeometry.MarkedCurves

variable (K T : Type) [Field K] [CommRing T] [Algebra (CoordinateRing K) T]
  [Algebra.Etale (CoordinateRing K) T] (r : Bool)

private abbrev W := actualEtaleNodePolynomialBranchRing K T r
private abbrev I := actualEtaleNodeBranchConductor K T r
private abbrev C := actualEtaleNodeBranchDifferentials K T r
private abbrev a :=
  let _ := actualEtaleNodePolynomialBranchAlgebra K T r
  algebraMap (Polynomial K) (W K T r) Polynomial.X
private abbrev g {R : Type} [CommRing R] (s : R) : Ideal.span ({s} : Set R) :=
  ⟨s, Ideal.subset_span (Set.mem_singleton _)⟩

private theorem branchRegular : IsRegular (a K T r) := by
  let _ := actualEtaleNodePolynomialBranchAlgebra K T r
  let _ := actualEtaleNodePolynomialBranch_etale K T r
  exact actualRegularPrincipalEquation_algebraMap (Polynomial K) Polynomial.X
    (isRegular_iff_ne_zero'.mpr Polynomial.X_ne_zero) (W K T r)

private def branchIdealIso : I K T r ≃ₗ[W K T r] Ideal.span {a K T r} :=
  LinearEquiv.ofEq _ _ (actualEtaleNodePolynomialBranch_conductor_eq_span K T r)

private theorem branchIdealIso_generator :
    branchIdealIso K T r (actualEtaleNodeBranchConductorGenerator K T r) = g (a K T r) := by
  apply Subtype.ext
  rfl

variable {A : Type} [CommRing A] [Algebra K A] [Algebra A T] [Algebra.Etale A T]
  (hTower : let _ := actualEtaleNodeGroundAlgebra K T; IsScalarTower K A T)
  (L : ActualRelativeAffineCanonicalLine K A)
  (S : Type) [CommRing S] [Algebra (W K T r) S] [Algebra.Etale (W K T r) S] [Algebra K S]
  (hS : let _ := actualEtaleNodeBranchGroundAlgebra K T r; IsScalarTower K (W K T r) S)

set_option maxRecDepth 2400 in
set_option maxHeartbeats 1900000 in
-- Extend the original line and its regular conductor coefficients through one actual étale ring.
include hTower hS in
/-- The actual original affine canonical line, extended further
through any genuine affine étale refinement of the normalized
branch, is the Hom of the exact extended conductor into its
genuine original regular differentials. -/
def actualNormalizedEtaleLocalizedCanonicalIso :
    let _ := actualEtaleNodeBranchChartAlgebra K T r
    S ⊗[W K T r] (W K T r ⊗[T] (T ⊗[A] L.coefficientModule)) ≃ₗ[S]
      (Ideal.span {algebraMap (W K T r) S (a K T r)} →ₗ[S] Ω[S⁄K]) := by
  let _ := actualEtaleNodeBranchChartAlgebra K T r
  let _ := actualEtaleNodeBranchGroundAlgebra K T r
  let _ := hS
  let B := W K T r
  let e := actualAffineCanonicalOnOriginalNormalizedNodeBranch K T hTower L r ≪≫ₗ
    LinearEquiv.congrLeft (C K T r) B (branchIdealIso K T r)
  exact AlgebraTensorModule.congr (LinearEquiv.refl S S) e ≪≫ₗ
    actualPrincipalIdealHom_scalarChange B (a K T r) (branchRegular K T r) (C K T r) S ≪≫ₗ
    LinearEquiv.congrRight (tensorKaehlerEquivOfFormallyEtale K B S)

set_option maxRecDepth 2700 in
set_option maxHeartbeats 2200000 in
-- Compare the original fundamental differential on the exact extended Cartier generator.
/-- The scalar-extended comparison keeps the fundamental differential
on the literal conductor generator and uses the original source
differential on the same étale refinement. -/
theorem actualNormalizedEtaleLocalizedCanonicalIso_fundamental
    (ω : let _ := actualEtaleNodeGroundAlgebra K T; Ω[T⁄K]) :
    let _ := actualEtaleNodeGroundAlgebra K T
    let _ := actualEtaleNodeBranchChartAlgebra K T r
    let _ := actualEtaleNodeBranchGroundAlgebra K T r
    let _ := hTower
    let _ := hS
    actualNormalizedEtaleLocalizedCanonicalIso K T r hTower L S hS
      ((1 : S) ⊗ₜ[W K T r] ((1 : W K T r) ⊗ₜ[T] L.extensionFundamental (T := T) ω))
      (g (algebraMap (W K T r) S (a K T r))) =
      algebraMap (W K T r) S (a K T r) • tensorKaehlerEquivOfFormallyEtale K (W K T r) S
        ((1 : S) ⊗ₜ[W K T r] actualNormalizedNodeBranchDifferentialMap K T r ω) := by
  let _ := actualEtaleNodeGroundAlgebra K T
  let _ := actualEtaleNodeBranchChartAlgebra K T r
  let _ := actualEtaleNodeBranchGroundAlgebra K T r
  let _ := hTower
  let _ := hS
  let B := W K T r
  let z := L.extensionFundamental (T := T) ω
  let t := actualAffineCanonicalOnOriginalNormalizedNodeBranch K T hTower L r ((1 : B) ⊗ₜ[T] z)
  let κ := tensorKaehlerEquivOfFormallyEtale K B S
  let J : Ideal B := Ideal.span {a K T r}
  let t' : J →ₗ[B] C K T r := t.comp (branchIdealIso K T r).symm.toLinearMap
  let d := actualNormalizedNodeBranchDifferentialMap K T r ω
  have h₀ : t' (g (a K T r)) = a K T r • d := by
    change t ((branchIdealIso K T r).symm (g (a K T r))) = _
    rw [← branchIdealIso_generator, LinearEquiv.symm_apply_apply]
    exact actualAffineCanonicalOnOriginalNormalizedNodeBranch_fundamental K T hTower L r ω
  change κ
    (actualPrincipalIdealHom_scalarChange B (a K T r) (branchRegular K T r) (C K T r) S
      ((AlgebraTensorModule.congr (LinearEquiv.refl S S)
        (actualAffineCanonicalOnOriginalNormalizedNodeBranch K T hTower L r ≪≫ₗ
          LinearEquiv.congrLeft (C K T r) B (branchIdealIso K T r)))
        ((1 : S) ⊗ₜ[B] ((1 : B) ⊗ₜ[T] z))) (g (algebraMap B S (a K T r)))) =
          algebraMap B S (a K T r) • κ ((1 : S) ⊗ₜ[B] d)
  rw [AlgebraTensorModule.congr_tmul, LinearEquiv.refl_apply]
  change κ
    (actualPrincipalIdealHom_scalarChange B (a K T r) (branchRegular K T r) (C K T r) S
      ((1 : S) ⊗ₜ[B] t') (g (algebraMap B S (a K T r)))) = _
  rw [actualPrincipalIdealHom_scalarChange_apply_tmul, h₀, ← TensorProduct.smul_tmul]
  have hT : (a K T r • (1 : S)) ⊗ₜ[B] d =
      algebraMap B S (a K T r) • ((1 : S) ⊗ₜ[B] d) := by
    rw [TensorProduct.smul_tmul', Algebra.smul_def]
    rfl
  rw [hT, map_smul]

end WP.AlgebraicGeometry.MarkedCurves
