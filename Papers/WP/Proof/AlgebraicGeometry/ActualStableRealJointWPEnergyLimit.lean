import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCostIntegral

/-! Weak convergence for the actual two-form from integrable curvature and energy. -/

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

namespace SmoothCurves.Metrics
variable {hr} (M : Metrics hr) (H : Height hr)

variable {k : ℕ} {K : Set (RealModel (WP.dimension g n))} (i : Index (families hr))
  (e : k + 2 = 2 * WP.dimension g n)

theorem energy_limit (hk : IsCompact K) (hi : K ⊆ (charts hr).C.chart i)
    (h : IntegrableOn (M.cutoffCost H i) K)
    (τ : V → Alt d₀ k) (hτ : ContinuousOn τ K) :
    let U := M.connections.potential 0
    let u (j : ℕ) (x : V) := TestDensity.value e (τ x) ((U.compactForm H j).val.val i x)
    let f (x : V) := TestDensity.value e (τ x) (extDeriv (U.form i) x)
    IntegrableOn f K ∧ Tendsto (fun j => ∫ x in K, u j x) atTop (𝓝 (∫ x in K, f x)) := by
  intro U u f
  obtain ⟨D, hd⟩ := hk.exists_bound_of_continuousOn hτ
  obtain ⟨C, hC, hc⟩ := Gauge.transition_bound
  obtain ⟨L, hL, htest⟩ := Boundary.test_bound e (abs_nonneg D)
  let b := fun x => L * ((2 + 2 * C) * M.cutoffCost H i x)
  have hb : IntegrableOn b K := (h.const_mul (2 + 2 * C)).const_mul L
  have hm (j : ℕ) : AEStronglyMeasurable (u j) (volume.restrict K) := by
    have hc : ContinuousOn ((U.compactForm H j).val.val i) K := fun x hx =>
      ((charts hr).C.smoothAt (U.compactForm H j).val i (hi hx)).continuousAt.continuousWithinAt
    have hu : ContinuousOn (u j) K :=
      ((TestDensity.top_continuous e).comp_continuousOn
        (((actualRealContinuousWedge k 2).continuous.comp_continuousOn hτ).clm_apply hc)).eval
          continuousOn_const
    exact hu.aestronglyMeasurable hk.measurableSet
  have hs : ∀ᵐ x ∂volume.restrict K, x ∈ K ∧ x ∈ smoothOpen hr i := by
    apply (ae_restrict_iff' hk.measurableSet).mpr
    filter_upwards [Drop.ae_curve hr i] with x hx hy
    exact ⟨hy, hi hy, hx (hi hy)⟩
  have ha (j : ℕ) : ∀ᵐ x ∂volume.restrict K, ‖u j x‖ ≤ b x :=
    hs.mono fun x hx => (htest (τ x) _ ((hd x hx.1).trans (le_abs_self _))).trans
      (mul_le_mul_of_nonneg_left (M.cutoff_estimate H i hC hc j hx.2) hL)
  have hl : ∀ᵐ x ∂volume.restrict K, Tendsto (fun j => u j x) atTop (𝓝 (f x)) := by
    filter_upwards [hs] with x hx
    apply tendsto_nhds_of_eventually_eq
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_gt_atTop (H.value i x + 1))] with j hj
    exact congrArg (TestDensity.value e (τ x)) (U.compact_apply H j i hx.2 hj)
  exact ⟨⟨aestronglyMeasurable_of_tendsto_ae _ hm hl,
    hasFiniteIntegral_of_dominated_convergence hb.hasFiniteIntegral ha hl⟩,
    tendsto_integral_of_dominated_convergence b hm hb ha hl⟩

end SmoothCurves.Metrics

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
