import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCuspGreenProduct

/-! The Green kernel of a compactly supported radial test. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Filter Metric Set InnerProductSpace Laplacian
open scoped ContDiff Topology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale.Pieces.Moving ComplexEtale.Pieces.Moving.FibreIntegral
namespace Physical.Liouville
namespace Puncture

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f g : ℂ → ℝ} {x : ℂ} {r : ℝ}

local notation "D" r:max => closedBall (0 : ℂ) r
local notation "S" r:max => sphere (0 : ℂ) r

variable {a : E} {s : ℝ} {u v : E × ℂ → ℝ}
local notation "K" => ball a s


open MeasureTheory Boundary
open scoped Real
open Plane

variable {w : ℂ → ℝ} {z : ℂ}

theorem test_bounds (hw : FibreIntegral.Test w) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z ∈ tsupport w,
      ‖w z‖ ≤ B ∧ ‖dd w z‖ ≤ B ∧ ‖dir 1 w z‖ ≤ B ∧ ‖dir Complex.I w z‖ ≤ B := by
  let k := fun z => ‖w z‖ + ‖dd w z‖ + ‖dir 1 w z‖ + ‖dir Complex.I w z‖
  have hc : Continuous (dd w) := continuous_iff_continuousAt.mpr
    fun _ => (dd_cont hw.smooth.contDiffAt).continuousAt
  have hk : Continuous k := ((hw.smooth.continuous.norm.add hc.norm).add
    (smooth_dir hw.smooth _).continuous.norm).add (smooth_dir hw.smooth _).continuous.norm
  obtain ⟨B, hB⟩ := (show IsCompact (tsupport w) from hw.compact).exists_bound_of_continuousOn
    hk.continuousOn
  refine ⟨max B 0, le_max_right _ _, fun z hz => ?_⟩
  have ht : k z ≤ max B 0 := (le_abs_self _).trans ((hB z hz).trans (le_max_left _ _))
  unfold k at ht
  have h₁ := norm_nonneg (w z)
  have h₂ := norm_nonneg (dd w z)
  have h₃ := norm_nonneg (dir 1 w z)
  have h₄ := norm_nonneg (dir Complex.I w z)
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem cutoff_cost (hw : FibreIntegral.Test w) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ a : ℝ, 0 < a → ∀ z ∈ tsupport w, z ≠ 0 →
      ‖dd (w * annulus a) z‖ ≤ M * cost z := by
  obtain ⟨B, hb, hw'⟩ := test_bounds hw
  obtain ⟨C, hc, he⟩ := shell_bounds
  let d := -(4 * π)⁻¹ * 2
  refine ⟨B + B * C + ‖d‖ * (B * C + B * C), by positivity, ?_⟩
  intro a ha z hz hn
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hw' z hz
  obtain ⟨h₅, h₆⟩ := he a ha z hn
  have h₇ : ‖annulus a z‖ ≤ cost z :=
    (Real.norm_of_nonneg (annulus_range a z).1).le.trans
      ((annulus_range a z).2.trans (cost_ge z))
  rw [product_dd hw.smooth (annulus_smooth ha), add_mul, add_mul, mul_assoc B,
    mul_assoc ‖d‖, add_mul, mul_assoc B]
  apply (norm_add_le _ _).trans
  refine add_le_add ((norm_add_le _ _).trans ?_) ?_
  · rw [norm_mul, norm_mul]
    exact add_le_add (mul_le_mul h₂ h₇ (norm_nonneg _) hb) (mul_le_mul h₁ h₅ (norm_nonneg _) hb)
  rw [norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply (norm_add_le _ _).trans
  rw [norm_mul, norm_mul]
  exact add_le_add (mul_le_mul h₃ (h₆ 1 norm_one) (norm_nonneg _) hb)
    (mul_le_mul h₄ (h₆ _ Complex.norm_I) (norm_nonneg _) hb)

end Puncture
end Physical.Liouville
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
