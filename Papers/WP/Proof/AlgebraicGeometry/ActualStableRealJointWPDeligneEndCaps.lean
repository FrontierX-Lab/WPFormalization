import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCollarFamily

/-! Total control of a finite family of compact and hyperbolic pieces in complex coordinates. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set

variable {g n : ℕ} (hr : 2 < 2 * g + n)

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint
open Forget Forget.Descent Pieces Pieces.Moving
open Collision (stable_succ dimension_succ)
open Collision.FibrePatch Forget.Fibre.System
open Physical Physical.SmoothCurves Physical.Holonomy.Goldman.Periods
namespace Drop

attribute [local instance] finiteType
local notation "hr₁" => stable_succ hr
local notation "V" => RealModel (WP.dimension g n)
local notation "Idx" => Index (families hr)
local notation "d₀" => WP.dimension g n
local notation "c₀" => complexify d₀
local notation "R₀" => comparisons hr
local notation "D₀" => dimension_succ hr

open scoped Real

open Physical.Boundary

variable {α β : Type} {B : ℝ} {K : Set ℂ}
    (f : α → ℂ → ℝ) (a : β → ℝ) (C : β → CollarPatch B)

def pieceDensity : α ⊕ β → ℂ → ℝ
  | .inl j => f j
  | .inr j => fun z => a j * (C j).part.indicator
      (collarDensity (C j).logArea (C j).reference) (Complex.measurableEquivRealProd z)

variable [Fintype α] [Fintype β]

def totalCap (α : Type) [Fintype α] (K : Set ℂ) (B : ℝ) :=
  (∑ _ : α, ∫ _ : ℂ in K, B) + ∑ j, ‖a j‖ * collarCap B

theorem piece_bound (hB : 0 ≤ B) (hk : IsCompact K)
    (hf : ∀ j, ∀ᵐ z, ‖f j z‖ ≤ K.indicator (fun _ => B) z) :
    ‖∑ j, ∫ z, pieceDensity f a C j z‖ ≤ totalCap a α K B := by
  refine (norm_sum_le _ _).trans ?_
  rw [Fintype.sum_sum_type]
  apply add_le_add
  · refine Finset.sum_le_sum ?_
    intro j _
    rw [← integral_indicator hk.measurableSet]
    exact norm_integral_le_of_norm_le
      ((integrable_indicator_iff hk.measurableSet).mpr (integrableOn_const hk.measure_lt_top.ne))
      (hf j)
  refine Finset.sum_le_sum ?_
  intro j _
  simp only [pieceDensity]
  rw [integral_const_mul, Complex.volume_preserving_equiv_real_prod.integral_comp',
    integral_indicator (C j).measurable, norm_mul]
  exact mul_le_mul_of_nonneg_left ((C j).estimate hB).2 (norm_nonneg _)

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
