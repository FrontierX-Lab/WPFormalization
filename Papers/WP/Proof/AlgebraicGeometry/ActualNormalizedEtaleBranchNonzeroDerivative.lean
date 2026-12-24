import Papers.WP.Proof.AlgebraicGeometry.ActualEtaleGroundNonzeroDerivation
import Papers.WP.Proof.AlgebraicGeometry.ActualNormalizedNodeBranchSmoothGround

/-! The genuine nonzero original branch derivative detects a
nonvanishing original affine function after actual étale refinement. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open KaehlerDifferential TensorProduct WP.Geometry.NodeAlgebra
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves

variable (K T : Type) [Field K] [CommRing T] [Algebra (CoordinateRing K) T]
  [Algebra.Etale (CoordinateRing K) T] (r : Bool)

private abbrev W := actualEtaleNodePolynomialBranchRing K T r
private abbrev z := if r then yClass K else xClass K

set_option maxHeartbeats 1200000 in
-- The chart and polynomial structural maps meet at the exact chosen split branch coordinate.
omit [Algebra.Etale (CoordinateRing K) T] in
/-- The chosen node variable restricts through the original étale
chart to the actual normalized branch coordinate. -/
theorem actualEtaleNodeBranch_originalCoordinate :
    let _ := actualEtaleNodeBranchChartAlgebra K T r
    let _ := actualEtaleNodePolynomialBranchAlgebra K T r
    algebraMap T (W K T r) (algebraMap (CoordinateRing K) T (z K r)) =
      algebraMap (Polynomial K) (W K T r) Polynomial.X := by
  let _ : Algebra (CoordinateRing K) (Polynomial K) :=
    (if r then rightBranch K else leftBranch K).toRingHom.toAlgebra
  let _ := actualEtaleNodeBranchChartAlgebra K T r
  let _ := actualEtaleNodePolynomialBranchAlgebra K T r
  have ha : algebraMap (CoordinateRing K) (Polynomial K) (z K r) = Polynomial.X := by
    cases r
    · exact leftBranch_xClass K
    · exact rightBranch_yClass K
  change algebraMap (CoordinateRing K) T (z K r) ⊗ₜ[CoordinateRing K] (1 : Polynomial K) =
    (1 : T) ⊗ₜ[CoordinateRing K] Polynomial.X
  have ht : algebraMap (CoordinateRing K) T (z K r) = z K r • (1 : T) := by
    rw [Algebra.smul_def, mul_one]
  rw [ht, TensorProduct.smul_tmul, Algebra.smul_def, mul_one, ha]

variable {S : Type} [CommRing S] [Nontrivial S] [Algebra K S]
  [Algebra (W K T r) S] [Algebra.Etale (W K T r) S]

set_option maxHeartbeats 1200000 in
-- The branch coordinate is a genuine basis of polynomial differentials and stays a basis after étale extension.
/-- The original branch coordinate has nonzero derivative under any
actual nonempty affine étale refinement of that branch. -/
theorem actualEtaleNodeBranch_originalCoordinate_derivative_nonzero
    (h : let _ := actualEtaleNodeBranchGroundAlgebra K T r; IsScalarTower K (W K T r) S) :
    let _ := actualEtaleNodePolynomialBranchAlgebra K T r
    D K S (algebraMap (W K T r) S (algebraMap (Polynomial K) (W K T r) Polynomial.X)) ≠ 0 := by
  let _ := actualEtaleNodeBranchGroundAlgebra K T r
  let _ := actualEtaleNodePolynomialBranchAlgebra K T r
  let _ := actualEtaleNodePolynomialBranch_etale K T r
  let _ := h
  let P := Polynomial K
  let B := W K T r
  let _ : IsScalarTower K P B := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let e₁ := tensorKaehlerEquivOfFormallyEtale K P B
  let e₂ := tensorKaehlerEquivOfFormallyEtale K B S
  let E := e₂.symm ≪≫ₗ AlgebraTensorModule.congr (LinearEquiv.refl S S) e₁.symm
  change D K S (algebraMap B S (algebraMap P B Polynomial.X)) ≠ 0
  intro hD
  have h₀ := congrArg E hD
  change AlgebraTensorModule.congr (LinearEquiv.refl S S) e₁.symm
    (e₂.symm (D K S (algebraMap B S (algebraMap P B Polynomial.X)))) =
      AlgebraTensorModule.congr (LinearEquiv.refl S S) e₁.symm (e₂.symm 0) at h₀
  rw [tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap, AlgebraTensorModule.congr_tmul,
    LinearEquiv.refl_apply, tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap,
    map_zero, map_zero] at h₀
  let e₃ := AlgebraTensorModule.congr (LinearEquiv.refl B B) (polynomialEquiv K)
  let e₄ := AlgebraTensorModule.congr (LinearEquiv.refl S S)
    (e₃ ≪≫ₗ AlgebraTensorModule.rid P B B)
  have h₁ := congrArg (fun x ↦ AlgebraTensorModule.rid B S S (e₄ x)) h₀
  have hD₀ : (polynomialEquiv K) (D K P Polynomial.X) = (1 : P) := by
    change (polynomialEquiv K) (D K (Polynomial K) Polynomial.X) = 1
    rw [polynomialEquiv_D, Polynomial.derivative_X]
  have hE₃ : e₃ ((1 : B) ⊗ₜ[P] D K P Polynomial.X) = (1 : B) ⊗ₜ[P] (1 : P) := by
    change (AlgebraTensorModule.congr (LinearEquiv.refl B B) (polynomialEquiv K))
      ((1 : B) ⊗ₜ[P] D K P Polynomial.X) = _
    rw [AlgebraTensorModule.congr_tmul, LinearEquiv.refl_apply, hD₀]
  have h₂ : AlgebraTensorModule.rid B S S (e₄
      ((1 : S) ⊗ₜ[B] ((1 : B) ⊗ₜ[P] D K P Polynomial.X))) = 1 := by
    dsimp only [e₄]
    rw [AlgebraTensorModule.congr_tmul, LinearEquiv.refl_apply, LinearEquiv.trans_apply, hE₃]
    rw [AlgebraTensorModule.rid_tmul, AlgebraTensorModule.rid_tmul, one_smul, one_smul]
  rw [h₂, map_zero, map_zero] at h₁
  exact one_ne_zero h₁

variable {A : Type} [CommRing A] [Algebra K A] [Algebra A T] [Algebra.Etale A T]

set_option maxHeartbeats 1450000 in
-- Derivatives from the original curve detect the genuine branch coordinate on the chosen étale source.
/-- At least one genuine original affine function has nonzero
differential on the genuine nonempty affine étale branch refinement. -/
theorem exists_actualEtaleNodeBranch_originalSourceFunction_derivative_nonzero
    (hAT : let _ := actualEtaleNodeGroundAlgebra K T; IsScalarTower K A T)
    (hWS : let _ := actualEtaleNodeBranchGroundAlgebra K T r; IsScalarTower K (W K T r) S) :
    let _ := actualEtaleNodeBranchChartAlgebra K T r
    ∃ x : A, D K S (algebraMap (W K T r) S (algebraMap T (W K T r) (algebraMap A T x))) ≠ 0 := by
  let B := W K T r
  let _ := actualEtaleNodeGroundAlgebra K T
  let _ := actualEtaleNodeBranchChartAlgebra K T r
  let _ := actualEtaleNodeBranchGroundAlgebra K T r
  let _ := actualEtaleNodePolynomialBranchAlgebra K T r
  let _ := actualEtaleNodeBranchOverGround K T r
  let _ := hAT
  let _ := hWS
  let _ : Algebra T S := ((algebraMap B S).comp (algebraMap T B)).toAlgebra
  let hTS : IsScalarTower K T S := IsScalarTower.of_algebraMap_eq fun c ↦
    (IsScalarTower.algebraMap_apply K B S c).trans
      (congrArg (algebraMap B S) (IsScalarTower.algebraMap_apply K T B c))
  let _ := hTS
  let t := algebraMap (CoordinateRing K) T (z K r)
  have ht : D K S (algebraMap T S t) ≠ 0 := by
    change D K S (algebraMap B S (algebraMap T B (algebraMap (CoordinateRing K) T (z K r)))) ≠ 0
    rw [actualEtaleNodeBranch_originalCoordinate]
    exact actualEtaleNodeBranch_originalCoordinate_derivative_nonzero K T r hWS
  exact exists_actualEtaleGround_nonzeroDerivative (A := A) (T := T) (S := S) t ht

end WP.AlgebraicGeometry.MarkedCurves
