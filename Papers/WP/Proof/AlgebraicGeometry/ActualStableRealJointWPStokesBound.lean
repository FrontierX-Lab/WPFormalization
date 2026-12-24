import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPStokesPrimitivePower
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFatouBound

/-! Mass comparison on a compact set by transgression of the actual volume forms. -/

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


open ContinuousAlternatingMap
namespace Boundary

variable {d : ℕ}
local notation "E" => RealModel d
local notation "W" => actualRealContinuousWedge

theorem exact_density_continuous {a : E → Alt d 1} (ha : ContDiff ℝ ∞ a) :
    Continuous (fun x => liouville (extDeriv a x)) :=
  (liouville_continuous d).comp ((alternatizeUncurryFinCLM ℝ E ℝ).continuous.comp
    (ha.continuous_fderiv (by simp)))

theorem stokes_eq {K : Set E} (hk : IsCompact K) {a b : E → Alt d 1}
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (hs : tsupport (a - b) ⊆ K) :
    (∫ x in K, liouville (extDeriv a x)) = ∫ x in K, liouville (extDeriv b x) := by
  rw [← sub_eq_zero, ← integral_sub
    ((exact_density_continuous ha).continuousOn.integrableOn_compact hk)
    ((exact_density_continuous hb).continuousOn.integrableOn_compact hk),
    setIntegral_eq_integral_of_forall_compl_eq_zero]
  · simp_rw [liouville, ← sub_div]
    rw [integral_div, power_stokes hk ha hb hs, zero_div]
  intro x hx
  rw [(agree_near hs hx).extDeriv_eq, sub_self]

theorem stokes_bound {K : Set E} (hk : IsCompact K) (a b : E → Alt d 1)
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (hs : tsupport (a - b) ⊆ K)
    (hn : ∀ x ∈ K, 0 ≤ liouville (extDeriv a x))
    (U : Set E) (_hu : MeasurableSet U) (hi : U ⊆ K) :
    (∫ x in U, liouville (extDeriv a x)) ≤ ∫ x in K, liouville (extDeriv b x) := by
  rw [← stokes_eq hk ha hb hs]
  exact setIntegral_mono_set
    ((exact_density_continuous ha).continuousOn.integrableOn_compact hk)
    ((ae_restrict_mem hk.measurableSet).mono hn) (Eventually.of_forall hi)

theorem stokes_integrable {K : Set E} (hk : IsCompact K) (a : ℕ → E → Alt d 1)
    (b : E → Alt d 1) (ha : ∀ j, ContDiff ℝ ∞ (a j)) (hb : ContDiff ℝ ∞ b)
    (hs : ∀ j, tsupport (a j - b) ⊆ K)
    (hn : ∀ j, ∀ x ∈ K, 0 ≤ liouville (extDeriv (a j) x))
    {U : Set E} (hu : MeasurableSet U) (hi : U ⊆ K) {f : E → ℝ}
    (hf : ContinuousOn f U)
    (he : ∀ x ∈ U, ∀ᶠ j in atTop, f x = liouville (extDeriv (a j) x)) :
    IntegrableOn f U := by
  let r (j : ℕ) := K.indicator (fun x => liouville (extDeriv (a j) x))
  refine fatou_bound hu (hf.aestronglyMeasurable hu) r (∫ x in K, liouville (extDeriv b x))
    (fun j => (integrable_indicator_iff hk.measurableSet).mpr
      ((exact_density_continuous (ha j)).continuousOn.integrableOn_compact hk))
    (fun j => indicator_nonneg (hn j)) ?_ ?_
  · intro j
    unfold r
    rw [integral_indicator hk.measurableSet]
    exact stokes_eq hk (ha j) hb (hs j)
  intro x hx
  filter_upwards [he x hx] with j hj
  unfold r
  rw [hj, Real.norm_of_nonneg (hn j x (hi hx)), indicator_of_mem (hi hx)]


end Boundary

end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
