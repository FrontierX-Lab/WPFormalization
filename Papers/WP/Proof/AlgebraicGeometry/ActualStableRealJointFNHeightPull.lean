import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNRecenter
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNSlowRatio

/-! Pull the height back by the actual analytic inverse coordinate germ. -/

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

open ComplexEtale.Crossing

namespace Coordinates

variable {U : Set (RealModel d)} {p : RealModel d} (C : Coordinates U p)

def change := C.smooth.toOpenPartialHomeomorph C.coord C.derivative (by simp)

theorem on_source : p ∈ C.change.source :=
  C.smooth.mem_toOpenPartialHomeomorph_source C.derivative (by simp)

theorem on_target : (0 : Model d) ∈ C.change.target := by
  have h := C.smooth.image_mem_toOpenPartialHomeomorph_target C.derivative (by simp)
  rwa [C.center] at h

theorem inverse_center : C.change.symm 0 = p := by
  rw [← C.center]
  exact C.change.left_inv C.on_source

theorem inverse_smooth : ContDiffAt ℝ ω C.change.symm 0 := by
  rw [← C.center]
  exact C.smooth.to_localInverse C.derivative (by simp)

theorem maps : ∀ᶠ x in 𝓝 p, x ∈ U → C.coord x ∈ poly (mask C.axes) := by
  have h : ∀ᶠ x in 𝓝 p, ∀ j, ‖C.coord x j‖ < 1 := by
    refine eventually_all.mpr fun j => ?_
    have ht : ContinuousAt (fun y => C.coord y j) p :=
      (continuous_apply j).continuousAt.comp C.smooth.continuousAt
    exact ht.norm.eventually (gt_mem_nhds (show ‖C.coord p j‖ < 1 by simp [C.center]))
  filter_upwards [C.exact_locus,h] with x hx hx' hu j
  refine ⟨fun hj => ⟨Complex.normSq_pos.mpr (hx.mp hu j ((selected _).mp hj)),?_⟩,hx' j⟩
  rw [Complex.normSq_eq_norm_sq]
  exact pow_lt_one₀ (norm_nonneg _) (hx' j) (by simp)

def frame (x : RealModel d) : RealModel d →L[ℝ] RealModel d :=
  (fderiv ℝ C.coord x).inverse.comp ((diagonal (mask C.axes) (C.coord x)).comp
    (complexify d).toContinuousLinearMap)

theorem pull_height {f : RealModel d → ℝ} (hf : ∀ᶠ x in 𝓝 p, ContDiffAt ℝ ∞ f x)
    (hz : ∀ᶠ x in 𝓝 p, x ∉ U → f x = 0) {a : ℝ} (ha : 0 < a)
    (h : ∀ᶠ x in 𝓝 p, a * C.value x ≤ f x) :
    let F := f ∘ C.change.symm
    LocallySmooth F ∧ ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ z in 𝓝 (0 : Model d),
      z ∈ poly (mask C.axes) → 0 < F z →
      ‖(fderiv ℝ (slow ∘ F) z).comp (diagonal (mask C.axes) z)‖ ≤ B := by
  let F := f ∘ C.change.symm
  have ht : Tendsto C.change.symm (𝓝 0) (𝓝 p) := by
    simpa only [C.inverse_center] using C.inverse_smooth.continuousAt.tendsto
  have hF : LocallySmooth F := by
    filter_upwards [ht.eventually hf,C.inverse_smooth.eventually (by simp)] with z h₁ h₂
    exact h₁.comp z (h₂.of_le le_top)
  refine ⟨hF,slow_ratio hF ha ?_ ?_⟩
  · filter_upwards [ht.eventually h,C.change.open_target.eventually_mem C.on_target]
      with z hz' hv
    have he : C.coord (C.change.symm z) = z := C.change.right_inv hv
    simpa only [value,he,Function.comp_apply] using hz'
  · filter_upwards [ht.eventually hz,ht.eventually C.exact_locus,
      C.change.open_target.eventually_mem C.on_target] with z hz' hv hw j hj h₀
    apply hz'
    intro h'
    apply hv.mp h' j hj
    rw [show C.coord (C.change.symm z) = z from C.change.right_inv hw,h₀]

end Coordinates
end Poincare
end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
