import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutWeakPush

/-! Fixed horizontal endpoints give a polynomial in the moment parameter. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter MeasureTheory Metric Set ContinuousAlternatingMap
open scoped Topology ContDiff Convolution
open WP.Geometry.Cohomology WP.External
namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak

open ComplexEtale Surface.Degree
variable {d k l : ℕ}
local notation "E" => RealModel d
local notation "W" => actualRealContinuousWedge


open Polynomial

theorem power_polynomial (Q T : Alt d 2) (j : ℕ) (L : Alt d (2 * j) →L[ℝ] ℝ) :
    ∃ p : Polynomial ℝ, p.natDegree ≤ j ∧
      ∀ t : ℝ, L (power (Q + t • T) j) = p.eval t := by
  induction j with
  | zero =>
    refine ⟨C (L (power Q 0)), by simp, ?_⟩
    intro t
    rw [eval_C]
    rfl
  | succ j ih =>
    let Y : Alt d (2 * j) →L[ℝ] Alt d 2 →L[ℝ] Alt d (2 * j + 2) := W _ _
    obtain ⟨p, hp, h₁⟩ := ih (L.comp (Y.flip Q))
    obtain ⟨q, hq, h₂⟩ := ih (L.comp (Y.flip T))
    refine ⟨p + Polynomial.X * q, (natDegree_add_le _ _).trans
      (max_le (Nat.le_succ_of_le hp) ((natDegree_mul_le).trans ?_)), ?_⟩
    · rw [natDegree_X, add_comm]
      exact Nat.succ_le_succ hq
    intro t
    rw [eval_add, eval_mul, eval_X, ← h₁, ← h₂]
    change L (Y (power (Q + t • T) j) (Q + t • T)) = _
    rw [_root_.map_add, map_smul, _root_.map_add, map_smul, smul_eq_mul]
    rfl

theorem transgress_polynomial (Q T B : Alt d 2) (θ : Alt d 1) (j : ℕ)
    (L : Alt d (2 * j + 1) →L[ℝ] ℝ) :
    ∃ p : Polynomial ℝ, p.natDegree ≤ j ∧ ∀ t : ℝ,
      L (transgress (Q + t • T) (B - (Q + t • T)) θ j) = p.eval t := by
  induction j with
  | zero =>
    refine ⟨C (L (transgress Q (B - Q) θ 0)), by simp, ?_⟩
    intro t
    rw [eval_C]
    rfl
  | succ j ih =>
    let Y : Alt d (2 * j + 1) →L[ℝ] Alt d 2 →L[ℝ] Alt d (2 * j + 1 + 2) := W _ _
    let Z : Alt d (2 * (j + 1)) →L[ℝ] Alt d 1 →L[ℝ] Alt d (2 * (j + 1) + 1) := W _ _
    obtain ⟨p, hp, h₁⟩ := ih (L.comp (Y.flip B))
    obtain ⟨q, hq, h₂⟩ := power_polynomial Q T (j + 1) (L.comp (Z.flip θ))
    refine ⟨p + q, (natDegree_add_le _ _).trans (max_le (Nat.le_succ_of_le hp) hq), ?_⟩
    intro t
    rw [eval_add, ← h₁, ← h₂, transgress, add_sub_cancel, _root_.map_add]
    rfl

theorem boundary_polynomial (Q T B : Alt d 2) (θ : Alt d 1) (ζ : E →L[ℝ] ℝ) :
    ∃ p : Polynomial ℝ, p.natDegree ≤ d ∧
      ∀ t : ℝ, boundaryFlux (Q + t • T) B θ ζ = p.eval t := by
  cases d with
  | zero => exact ⟨0, by simp, fun _ => (eval_zero).symm⟩
  | succ j =>
    let V := RealModel (j + 1)
    let R := Alt (j + 1) (2 * j + 1)
    let Y := ContinuousLinearMap.smulRightL ℝ V R ζ
    let L := alternatizeUncurryFinCLM (n := 2 * j + 1) ℝ V ℝ
    let e := Pi.basisFun ℝ (Fin (2 * j + 1 + 1))
    let w := ContinuousAlternatingMap.apply ℝ V ℝ e
    obtain ⟨p, hp, h⟩ := transgress_polynomial Q T B θ j
      ((((j + 1).factorial : ℝ)⁻¹) • (w.comp (L.comp Y)))
    refine ⟨p, Nat.le_succ_of_le hp, fun t => ?_⟩
    rw [← h, boundaryFlux, flux_succ, _root_.smul_apply, smul_eq_mul, div_eq_inv_mul]
    rfl

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak
