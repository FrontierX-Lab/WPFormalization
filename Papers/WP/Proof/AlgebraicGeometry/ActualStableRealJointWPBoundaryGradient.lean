import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBoundaryFrame

/-! The invariant slowly growing height has controlled squared directional derivatives. -/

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

open Pieces.Moving.FibreIntegral SmoothCurves
local notation "J" => SmoothCurves.rotation d

def triple (f : E → ℝ) (x : E) := Real.log (slower (f x))

theorem displaced_near {p : E} {c : E → Model d} (hc : ContinuousAt c p) (h : c p = 0) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ x in 𝓝 p, ∀ j, displaced false (c x j) ∈ disk ∧
      wide (displaced false (c x j)) ≤ K := by
  obtain ⟨K,hK,h'⟩ := displaced_bound
  refine ⟨K,hK,eventually_all.mpr (fun j => ?_)⟩
  have he : ContinuousAt (fun y => c y j) p := (continuous_apply j).continuousAt.comp hc
  exact he.eventually (by simpa only [h,Pi.zero_apply] using h')

namespace Coordinates

variable {U : Set (RealModel d)} {p : RealModel d} (C : Coordinates U p)

theorem gradient {f : E → ℝ} (hf : ∀ᶠ x in 𝓝 p, ContDiffAt ℝ ∞ f x)
    (hz : ∀ᶠ x in 𝓝 p, x ∉ U → f x = 0) (hp : ∀ x ∈ U, 0 < f x)
    (h : Dominates U p f) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ x in 𝓝 p, x ∈ U → ∀ u,
      (dir u (triple f) x) ^ 2 ≤ K * cost C.axes (C.coord x) (fderiv ℝ C.coord x u) := by
  let F := f ∘ C.change.symm
  obtain ⟨a,ha,hl⟩ := C.lower_product h
  obtain ⟨hF,B,hB,hB'⟩ := C.pull_height hf hz ha hl
  obtain ⟨A,hA,hA'⟩ := C.upper_product hf hz (by
    filter_upwards [hz] with x hx
    by_cases hu : x ∈ U
    · exact (hp x hu).le
    rw [hx hu])
  obtain ⟨K,hK,hK'⟩ := displaced_near C.smooth.continuousAt C.center
  let M := 1 + |Real.log A| + K
  have hc : Tendsto C.coord (𝓝 p) (𝓝 0) := by
    simpa only [C.center] using C.smooth.continuousAt.tendsto
  refine ⟨(B * M)^2,sq_nonneg _,?_⟩
  filter_upwards [hc.eventually hF,hc.eventually hB',C.maps,C.regular,
    C.change.open_source.eventually_mem C.on_source,hA',hK'] with x hx hx' hm hr hs h₁ h₂ hu u
  have he : slow ∘ f =ᶠ[𝓝 x] (slow ∘ F) ∘ C.coord := by
    filter_upwards [C.change.open_source.eventually_mem hs] with y hy
    have hy' : C.change.symm (C.coord y) = y := C.change.left_inv hy
    simp only [F,Function.comp_apply,hy']
  have hv : 0 < F (C.coord x) := by
    rw [show F (C.coord x) = f x from congrArg f (C.change.left_inv hs)]
    exact hp x hu
  have hd : DifferentiableAt ℝ (slow ∘ F) (C.coord x) :=
    ((slow_smooth hv).comp _ hx).differentiableAt (by simp)
  let v := fderiv ℝ C.coord x u
  let T := fderiv ℝ (slow ∘ F) (C.coord x)
  let D := diagonal (mask C.axes) (C.coord x)
  obtain ⟨w,hw,hb⟩ := inverse_diagonal (hm hu) (hp x hu) hA h₁ hK h₂ v
  have hq : HasFDerivAt (triple f)
      ((slower (f x))⁻¹ • (T.comp (fderiv ℝ C.coord x))) x :=
    (((hd.hasFDerivAt.comp x (hr.1.differentiableAt (by simp)).hasFDerivAt).congr_of_eventuallyEq
      he).const_add 2).log (slower_pos _).ne'
  have hj : ‖dir u (triple f) x‖ ≤ B * M * Real.sqrt (cost C.axes (C.coord x) v) := by
    rw [dir,hq.fderiv]
    change ‖(slower (f x))⁻¹ * T v‖ ≤ _
    rw [← hw,norm_mul,Real.norm_of_nonneg (inv_pos.mpr (slower_pos _)).le,← div_eq_inv_mul,
      div_le_iff₀ (slower_pos _),hw]
    have ht : ‖T v‖ = ‖(T.comp D) w‖ := by rw [← hw]; rfl
    rw [ht]
    refine ((T.comp D).le_opNorm w).trans ?_
    exact (mul_le_mul (hx' (hm hu) hv) hb (norm_nonneg _) hB).trans (le_of_eq (by
      unfold M
      ring))
  have hj' := pow_le_pow_left₀ (norm_nonneg _) hj 2
  have hn : 0 ≤ cost C.axes (C.coord x) v := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [Real.norm_eq_abs,sq_abs,mul_pow,Real.sq_sqrt hn] at hj'
  exact hj'

end Coordinates

end Poincare
end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
