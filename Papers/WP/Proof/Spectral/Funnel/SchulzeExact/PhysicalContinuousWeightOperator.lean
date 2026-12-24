import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.MeasuredEndCutoffOperator
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.CompactOpen

/-! A jointly moving continuous cutoff on a fixed compact physical chart
acts by an operator-norm continuous measured multiplication. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace WP.V5.Spectral.SchulzeExact

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

private theorem exists_compact_weight_multiplier (μ : Measure X) (w : C(X, ℂ)) :
    ∃ W : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ, ‖W‖ ≤ ‖w‖ ∧
      ∀ u : Lp ℂ 2 μ, W u =ᵐ[μ] fun q => w q * u q := by
  let M := ‖w‖₊
  have hP : MeasurePreserving (id : X → X) (μ.restrict univ) (μ.restrict univ) :=
    MeasurePreserving.id _
  exact exists_measured_region_cutoff_operator μ μ univ univ MeasurableSet.univ _ hP
    w w.continuous.measurable M (by simp) (fun q _ => ContinuousMap.norm_coe_le_norm w q)

private def compactWeightMultiplier (μ : Measure X) (w : C(X, ℂ)) :
    Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ := (exists_compact_weight_multiplier μ w).choose

private theorem compactWeightMultiplier_readout (μ : Measure X) (w : C(X, ℂ))
    (u : Lp ℂ 2 μ) : compactWeightMultiplier μ w u =ᵐ[μ] fun q => w q * u q :=
  (exists_compact_weight_multiplier μ w).choose_spec.2 u

/-- The exact measured multiplication by a continuous physical chart
weight, as a bounded linear map from the fixed chart's sup norm. -/
def physicalContinuousWeightOperator (μ : Measure X) :
    C(X, ℂ) →L[ℂ] Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  LinearMap.mkContinuous {
    toFun := compactWeightMultiplier μ
    map_add' := fun w v => by
      apply ContinuousLinearMap.ext
      intro u
      apply Lp.ext
      filter_upwards [compactWeightMultiplier_readout μ (w + v) u,
        compactWeightMultiplier_readout μ w u,compactWeightMultiplier_readout μ v u,
        Lp.coeFn_add (compactWeightMultiplier μ w u) (compactWeightMultiplier μ v u)] with
        q hQ hW hV hR
      change compactWeightMultiplier μ (w + v) u q =
        (compactWeightMultiplier μ w u + compactWeightMultiplier μ v u) q
      rw [hQ,hR,Pi.add_apply,hW,hV]
      exact add_mul _ _ _
    map_smul' := fun a w => by
      apply ContinuousLinearMap.ext
      intro u
      apply Lp.ext
      filter_upwards [compactWeightMultiplier_readout μ (a • w) u,
        compactWeightMultiplier_readout μ w u,Lp.coeFn_smul a (compactWeightMultiplier μ w u)] with
        q hQ hW hR
      change compactWeightMultiplier μ (a • w) u q = (a • compactWeightMultiplier μ w u) q
      rw [hQ,hR,Pi.smul_apply,hW]
      exact mul_assoc _ _ _ } 1 (fun w => by
        rw [one_mul]
        exact (exists_compact_weight_multiplier μ w).choose_spec.1)

/-- The operator acts on the measured original chart representatives by
ordinary pointwise multiplication. -/
theorem physicalContinuousWeightOperator_readout (μ : Measure X) (w : C(X, ℂ))
    (u : Lp ℂ 2 μ) : physicalContinuousWeightOperator μ w u =ᵐ[μ] fun q => w q * u q :=
  compactWeightMultiplier_readout μ w u

/-- Checking joint physical continuity in the chart and waist variables
suffices for joint operator-norm continuity of the exact chart weight. -/
theorem continuous_physical_weight_operator_of_uncurry {P : Type*} [TopologicalSpace P]
    (μ : Measure X) (w : P → C(X, ℂ))
    (h : Continuous (fun p : P × X => w p.1 p.2)) :
    Continuous (fun p => physicalContinuousWeightOperator μ (w p)) :=
  (physicalContinuousWeightOperator μ).continuous.comp
    (ContinuousMap.continuous_of_continuous_uncurry w h)

end WP.V5.Spectral.SchulzeExact
