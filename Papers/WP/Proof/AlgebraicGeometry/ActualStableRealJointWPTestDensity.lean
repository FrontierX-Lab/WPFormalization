import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPTruncate

/-! Natural test densities for currents of degree two in the real chart models. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set

variable {g n : ℕ} (hr : 2 < 2 * g + n)

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint
namespace Physical

local notation "V" => RealModel (WP.dimension g n)

open Pieces
local notation "Idx" => Index (families hr)
local notation "d₀" => WP.dimension g n

open ComplexEtale.Collision
namespace TestDensity
variable {d k : ℕ}
local notation "E₀" => RealModel d

def top {r : ℕ} (h : r = 2 * d) (α : Alt d r) : Alt d (2 * d) := h ▸ α

theorem top_comp {r : ℕ} (h : r = 2 * d) (α : Alt d r) (A : E₀ →L[ℝ] E₀) :
    top h (α.compContinuousLinearMap A) = (top h α).compContinuousLinearMap A := by
  subst r
  rfl

theorem top_norm {r : ℕ} (h : r = 2 * d) (α : Alt d r) :
    ‖top h α‖ = ‖α‖ := by
  subst r
  rfl

theorem top_continuous {r : ℕ} (h : r = 2 * d) : Continuous (top (d := d) h) := by
  subst r
  exact continuous_id

def value (h : k + 2 = 2 * d) (τ : Alt d k) (α : Alt d 2) : ℝ :=
  top h (actualRealContinuousWedge k 2 τ α) (Pi.basisFun ℝ (Fin (2 * d)))

theorem pullback (h : k + 2 = 2 * d) (τ : Alt d k) (α : Alt d 2) (A : E₀ →L[ℝ] E₀) :
    value h (τ.compContinuousLinearMap A) (α.compContinuousLinearMap A) =
      A.det * value h τ α := by
  let b := Pi.basisFun ℝ (Fin (2 * d))
  let α₀ := top h (actualRealContinuousWedge k 2 τ α)
  rw [value, actualRealContinuousWedge_compContinuousLinearMap, top_comp]
  change α₀ (A.toLinearMap ∘ b) = _
  have he : FibreCharts.orientation d (A.toLinearMap ∘ b) = A.det := by
    change b.det (A.toLinearMap ∘ b) = _
    rw [Module.Basis.det_comp, Module.Basis.det_self, mul_one]
  conv_lhs => rw [FibreCharts.top_tensor α₀]
  rw [ContinuousAlternatingMap.smul_apply, he, smul_eq_mul, mul_comm]
  rfl

theorem bound (h : k + 2 = 2 * d) {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (τ : Alt d k) (α : Alt d 2), ‖τ‖ ≤ B → ‖α‖ ≤ C →
      ‖value h τ α‖ ≤ M := by
  let A := ContinuousAlternatingMap.apply ℝ (RealModel d) ℝ (Pi.basisFun ℝ (Fin (2 * d)))
  let W := actualRealContinuousWedge (E := RealModel d) k 2
  refine ⟨‖A‖ * (‖W‖ * B * C), by positivity, ?_⟩
  intro τ α hτ hα
  refine (A.le_opNorm (top h (W τ α))).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  rw [top_norm]
  exact ((W τ).le_opNorm α).trans (mul_le_mul ((W.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left hτ (norm_nonneg _))) hα (norm_nonneg _) (by positivity))

end TestDensity
end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
