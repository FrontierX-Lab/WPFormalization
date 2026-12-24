import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNHeightPull
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNNodalHeight

/-! Uniform derivative estimates for the invariant exhaustion in each actual nodal chart. -/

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

theorem height_bound {f : RealModel d → ℝ} (hf : ∀ᶠ x in 𝓝 p, ContDiffAt ℝ ∞ f x)
    (hz : ∀ᶠ x in 𝓝 p, x ∉ U → f x = 0) (hp : ∀ x ∈ U, 0 < f x) {a : ℝ} (ha : 0 < a)
    (h : ∀ᶠ x in 𝓝 p, a * C.value x ≤ f x) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ x in 𝓝 p, x ∈ U →
      ‖(fderiv ℝ (slow ∘ f) x).comp (C.frame x)‖ ≤ B := by
  let F := f ∘ C.change.symm
  obtain ⟨hF,B,hB,hB'⟩ := C.pull_height hf hz ha h
  have hc : Tendsto C.coord (𝓝 p) (𝓝 0) := by
    simpa only [C.center] using C.smooth.continuousAt.tendsto
  let e := (complexify d).toContinuousLinearMap
  refine ⟨B * ‖e‖,by positivity,?_⟩
  filter_upwards [hc.eventually hF,hc.eventually hB',C.maps,C.regular,
    C.change.open_source.eventually_mem C.on_source] with x hx hx' hm hr hs hu
  have he : slow ∘ f =ᶠ[𝓝 x] (slow ∘ F) ∘ C.coord := by
    filter_upwards [C.change.open_source.eventually_mem hs] with y hy
    have hy' : C.change.symm (C.coord y) = y := C.change.left_inv hy
    simp only [F,Function.comp_apply,hy']
  have hv : 0 < F (C.coord x) := by
    rw [show F (C.coord x) = f x from congrArg f (C.change.left_inv hs)]
    exact hp x hu
  have hd : DifferentiableAt ℝ (slow ∘ F) (C.coord x) :=
    ((slow_smooth hv).comp _ hx).differentiableAt (by simp)
  let T := fderiv ℝ (slow ∘ F) (C.coord x)
  let D := diagonal (mask C.axes) (C.coord x)
  have eq : (fderiv ℝ (slow ∘ f) x).comp (C.frame x) = (T.comp D).comp e := by
    rw [he.fderiv_eq,fderiv_comp _ hd (hr.1.differentiableAt (by simp)),frame]
    obtain ⟨L,hL⟩ := hr.2.1
    rw [← hL,ContinuousLinearMap.inverse_equiv]
    apply ContinuousLinearMap.ext
    intro y
    change T (L (L.symm (D (e y)))) = T (D (e y))
    rw [ContinuousLinearEquiv.apply_symm_apply]
  rw [eq]
  exact ((T.comp D).opNorm_comp_le e).trans
    (mul_le_mul_of_nonneg_right (hx' (hm hu) hv) (norm_nonneg _))

end Coordinates

open Pieces
local notation "Idx" => Index (families hr)
local notation "d₀" => WP.dimension g n

theorem dominated_height (T : Test hr) (h : Test.Positive hr T)
    (i : Idx) (p : V) (hp : p ∈ (charts hr).C.chart i)
    (hT : Dominates (smoothOpen hr i) p (T.value i)) :
    ∃ (C : Coordinates (smoothOpen hr i) p) (B : ℝ), 0 ≤ B ∧
      ∀ᶠ x in 𝓝 p, x ∈ smoothOpen hr i →
        ‖(fderiv ℝ ((Test.height hr T h).value i) x).comp (C.frame x)‖ ≤ B := by
  obtain ⟨C,a,ha,hl⟩ := hT
  refine ⟨C,C.height_bound ?_ ?_ (h i) ha hl⟩
  · filter_upwards [((charts hr).C.chartOpen i).eventually_mem hp] with y hy
    exact (T.smooth i).contDiffAt (((charts hr).C.chartOpen i).mem_nhds hy)
  filter_upwards [((charts hr).C.chartOpen i).eventually_mem hp] with y hy
  exact T.zero i y hy

end Poincare
end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
