import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBoundaryShell

/-! The cusp height admits a bounded local potential in the original analytic coordinates. -/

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
namespace Coordinates

variable {U : Set (RealModel d)} {p : RealModel d} (C : Coordinates U p)

theorem barrier {F : Model d → Model d} (ha : AnalyticAt ℂ F (complexify d p))
    (he : C.coord = F ∘ complexify d) {f : E → ℝ} (hf : ∀ᶠ x in 𝓝 p, ContDiffAt ℝ ∞ f x)
    (hz : ∀ᶠ x in 𝓝 p, x ∉ U → f x = 0) (hp : ∀ x ∈ U, 0 < f x)
    (h : Dominates U p f) :
    ∃ (s : E → ℝ) (K : ℝ), 0 ≤ K ∧ ∀ᶠ x in 𝓝 p, x ∈ U →
      ‖s x‖ ≤ K ∧ ContDiffAt ℝ ∞ s x ∧ ∀ u,
      dir u (dir u s) x + dir (J u) (dir (J u) s) x ≤ -(dir u (triple f) x)^2 := by
  obtain ⟨L,hL,hg⟩ := C.gradient hf hz hp h
  obtain ⟨_,_,hn⟩ := displaced_near C.smooth.continuousAt C.center
  have had : ∀ᶠ x in 𝓝 p, x ∈ U → AnalyticAt ℂ F (complexify d x) ∧
      ∀ j, slotCoordinate C.axes F j (complexify d x) ∈ disk := by
    filter_upwards [C.maps,hn,(complexify d).continuousAt.eventually ha.eventually_analyticAt]
      with x hm hn' ha' hu
    refine ⟨ha',fun j => ?_⟩
    have hF : F (complexify d x) = C.coord x := (congrFun he x).symm
    rw [slotCoordinate,hF]
    cases hj : mask C.axes j
    · exact (hn' j).1
    · simpa only [displaced,↓reduceIte,add_zero] using (hm hu j).1 hj
  have ho : IsOpen U ∨ ∀ᶠ x in 𝓝 p, x ∈ U → U ∈ 𝓝 x := by
    right
    filter_upwards [C.exact_locus.eventually_nhds,C.regular] with x hx hr hu
    have hh (j : Fin d) : ∀ᶠ y in 𝓝 x, j ∈ C.axes → C.coord y j ≠ 0 := by
      by_cases hj : j ∈ C.axes
      · have hc : ContinuousAt (fun y => C.coord y j) x :=
          (continuous_apply j).continuousAt.comp hr.1.continuousAt
        exact (hc.eventually_ne (hr.2.2.mp hu j hj)).mono fun _ hy _ => hy
      exact Eventually.of_forall fun _ hj' => (hj hj').elim
    filter_upwards [hx,eventually_all.mpr hh] with y hy hh' using hy.mpr hh'
  have hm : ∀ᶠ x in 𝓝 p, x ∈ U → U ∈ 𝓝 x :=
    ho.elim (fun h' => Eventually.of_forall fun _ => h'.mem_nhds) id
  let t := shell C.axes F
  refine ⟨fun y => L * t y,L * d,by positivity,?_⟩
  filter_upwards [had.eventually_nhds,hg,hm] with x h₁ hx hm' hu
  have ht : ∀ᶠ y in 𝓝 x, AnalyticAt ℂ F (complexify d y) ∧
      ∀ j, slotCoordinate C.axes F j (complexify d y) ∈ disk := by
    filter_upwards [h₁,hm' hu] with y hy hy' using hy hy'
  obtain ⟨h₂,h₃,h₄⟩ := shell_good ht
  have hs : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ t y :=
    ht.eventually_nhds.mono fun _ hy => (shell_good hy).2.1
  refine ⟨?_,contDiffAt_const.mul h₃,fun u => ?_⟩
  · rw [norm_mul,Real.norm_of_nonneg hL]
    exact mul_le_mul_of_nonneg_left h₂ hL
  rw [second_const_mul hs,second_const_mul hs,← mul_add]
  apply (mul_le_mul_of_nonneg_left (h₄ u) hL).trans
  rw [mul_neg,neg_le_neg_iff]
  simpa only [he,Function.comp_apply] using hx hu u

end Coordinates

end Poincare
end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
