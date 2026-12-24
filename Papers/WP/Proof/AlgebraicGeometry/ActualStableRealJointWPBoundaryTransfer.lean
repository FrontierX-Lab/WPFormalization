import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBoundaryHolomorphic
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNHeightBound

/-! A smooth nonnegative defining function is controlled in every crossing chart. -/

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

namespace Poincare

variable {d : ℕ}
local notation "E" => RealModel d

open ComplexEtale.Crossing

namespace Coordinates

variable {U : Set (RealModel d)} {p : RealModel d} (C : Coordinates U p)

theorem upper_product {f : E → ℝ} (hf : ∀ᶠ x in 𝓝 p, ContDiffAt ℝ ∞ f x)
    (hz : ∀ᶠ x in 𝓝 p, x ∉ U → f x = 0) (hp : ∀ᶠ x in 𝓝 p, 0 ≤ f x) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ x in 𝓝 p, f x ≤ B * C.value x := by
  let F := f ∘ C.change.symm
  have ht : Tendsto C.change.symm (𝓝 0) (𝓝 p) := by
    simpa only [C.inverse_center] using C.inverse_smooth.continuousAt.tendsto
  have hF : LocallySmooth F := by
    filter_upwards [ht.eventually hf,C.inverse_smooth.eventually (by simp)] with z h₁ h₂
    exact h₁.comp z (h₂.of_le le_top)
  have h₀ : DoubleZero C.axes F := by
    apply double_of_nonneg (ht.eventually hp)
    filter_upwards [ht.eventually hz,ht.eventually C.exact_locus,
      C.change.open_target.eventually_mem C.on_target] with z hz' hv hw j hj h₀'
    apply hz'
    intro h'
    apply hv.mp h' j hj
    rw [show C.coord (C.change.symm z) = z from C.change.right_inv hw,h₀']
  obtain ⟨B,hB,h⟩ := h₀.bound hF
  have hc : Tendsto C.coord (𝓝 p) (𝓝 0) := by
    simpa only [C.center] using C.smooth.continuousAt.tendsto
  refine ⟨B+1,by positivity,?_⟩
  filter_upwards [hc.eventually h,C.change.open_source.eventually_mem C.on_source] with x hx hs
  rw [show F (C.coord x) = f x from congrArg f (C.change.left_inv hs)] at hx
  exact (le_abs_self _).trans (hx.trans
    (mul_le_mul_of_nonneg_right (lt_add_one B).le (C.nonnegative _)))

theorem lower_product {f : E → ℝ} (h : Dominates U p f) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ x in 𝓝 p, a * C.value x ≤ f x := by
  obtain ⟨D,b,hb,hl⟩ := h
  have hs : ∀ᶠ x in 𝓝 p, ContDiffAt ℝ ∞ C.value x := by
    filter_upwards [C.regular] with x hx
    exact smooth_product.contDiffAt.comp x (hx.1.of_le le_top)
  obtain ⟨B,hB,h⟩ := D.upper_product hs (C.exact_locus.mono fun _ he => C.zero he)
    (Eventually.of_forall C.nonnegative)
  refine ⟨b/B,by positivity,?_⟩
  filter_upwards [hl,h] with x hx hx'
  rw [div_mul_eq_mul_div,div_le_iff₀ hB]
  exact (mul_le_mul_of_nonneg_left hx' hb.le).trans
    ((show b * (B * D.value x) = b * D.value x * B by ring).trans_le
      (mul_le_mul_of_nonneg_right hx hB.le))

end Coordinates

end Poincare
end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
