import Mathlib.Analysis.InnerProductSpace.l2Space

/-! The original square-summable physical observation rows also control
operator-norm limits of the separated kernels. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Filter InnerProductSpace
open scoped ENNReal lp Topology

namespace WP.V5.Spectral.SchulzeExact

/-- A Hilbert basis row norm bounds the genuine operator norm. -/
theorem norm_operator_le_rectangular_rows {E H I : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (e : HilbertBasis I ℂ E) (A : E →L[ℂ] H) (u : lp (fun _ : I => H) 2)
    (hu : ∀ i, u i = A (e i)) : ‖A‖ ≤ ‖u‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  have hp : ((2 : ℝ≥0∞).toReal).HolderConjugate ((2 : ℝ≥0∞).toReal) := by
    rw [Real.holderConjugate_iff]
    norm_num
  let F (i : I) := e.repr x i • u i
  have hF : HasSum F (A x) := by
    simpa only [F,hu,map_smul] using A.hasSum (e.hasSum_repr x)
  have hBound := lp.tsum_mul_le_mul_norm hp (lp.toNorm (e.repr x)) (lp.toNorm u)
  have hAbs : Summable (fun i => ‖F i‖) := by
    simpa only [F,norm_smul,lp.toNorm,norm_nonneg,Real.norm_of_nonneg,norm_norm] using hBound.1
  have hB := hBound.2
  rw [lp.norm_toNorm,lp.norm_toNorm] at hB
  calc
    _ = ‖∑' i, F i‖ := by rw [hF.tsum_eq]
    _ ≤ ∑' i, ‖F i‖ := norm_tsum_le_tsum_norm hAbs
    _ ≤ ‖u‖ * ‖x‖ := by simpa only [F,norm_smul,lp.toNorm,norm_nonneg,Real.norm_of_nonneg,LinearIsometryEquiv.norm_map,mul_comm] using hB

/-- Continuous true Hilbert–Schmidt rows imply operator-norm continuity
without changing the original cross-coordinate matrix coefficients. -/
theorem continuous_operator_of_rectangular_rows {T E H I : Type*} [TopologicalSpace T]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (e : HilbertBasis I ℂ E) (A : T → E →L[ℂ] H) (u : T → lp (fun _ : I => H) 2)
    (hu : Continuous u) (hRow : ∀ t i, u t i = A t (e i)) : Continuous A := by
  apply continuous_iff_continuousAt.mpr
  intro t₀
  have hDom (t : T) : ‖A t-A t₀‖ ≤ ‖u t-u t₀‖ :=
    norm_operator_le_rectangular_rows e (A t-A t₀) (u t-u t₀) (fun i => by
      simp only [lp.coeFn_sub,Pi.sub_apply,hRow,ContinuousLinearMap.sub_apply])
  have hC : ContinuousAt (fun t => ‖u t-u t₀‖) t₀ :=
    (hu.continuousAt.sub continuousAt_const).norm
  have hU : Tendsto (fun t => ‖u t-u t₀‖) (𝓝 t₀) (𝓝 0) := by
    simpa only [sub_self,norm_zero] using hC.tendsto
  exact tendsto_iff_dist_tendsto_zero.mpr (by
    simp_rw [dist_eq_norm]
    exact squeeze_zero (fun _ => norm_nonneg _) hDom hU)

end WP.V5.Spectral.SchulzeExact
