import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Dominated convergence on locally supported L² representatives. -/

noncomputable section
set_option autoImplicit false

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology

namespace WP.V5.Spectral.SchulzeExact

variable {X : Type*} [MeasurableSpace X] {m : Measure X}

theorem norm_L2_sub_sq_eq_integral (x y : Lp ℂ 2 m)
    (f g : X → ℂ) (hf : ⇑x =ᵐ[m] f) (hg : ⇑y =ᵐ[m] g) :
    ‖x - y‖ ^ 2 = ∫ q, ‖f q - g q‖ ^ 2 ∂m := by
  let d := x - y
  have hSelf : ‖d‖ ^ 2 = (inner ℂ d d).re := (inner_self_eq_norm_sq (𝕜 := ℂ) d).symm
  change ‖d‖ ^ 2 = _
  rw [hSelf,L2.inner_def]
  change RCLike.re (∫ q, inner ℂ (d q) (d q) ∂m) = _
  rw [← integral_re (L2.integrable_inner (𝕜 := ℂ) d d)]
  apply integral_congr_ae
  filter_upwards [hf,hg,Lp.coeFn_sub x y] with q hq hq' hd
  have hD : d q = f q - g q := by simpa only [Pi.sub_apply,hq,hq'] using hd
  rw [hD]
  exact inner_self_eq_norm_sq (𝕜 := ℂ) _

/-- A square-integrable original kernel envelope gives strong L²
continuity, also when the varying support lies on a noncompact end. -/
theorem continuousAt_L2_of_dominated_square {T : Type*} [TopologicalSpace T]
    [FirstCountableTopology T] {t₀ : T} (x : T → Lp ℂ 2 m) (F : T → X → ℂ)
    (hRep : ∀ t, ⇑(x t) =ᵐ[m] F t)
    (hMeas : ∀ t, AEStronglyMeasurable (F t) m)
    (hTime : ∀ᵐ q ∂m, ContinuousAt (fun t => F t q) t₀)
    (b : X → ℝ) (hb : Integrable b m)
    (hDom : ∀ᶠ t in 𝓝 t₀, ∀ᵐ q ∂m, ‖F t q - F t₀ q‖^2 ≤ b q) :
    ContinuousAt x t₀ := by
  let D (t : T) (q : X) := ‖F t q - F t₀ q‖^2
  have hDMeas (t : T) : AEStronglyMeasurable (D t) m :=
    ((hMeas t).sub (hMeas t₀)).norm.pow 2
  have hDom' : ∀ᶠ t in 𝓝 t₀, ∀ᵐ q ∂m, ‖D t q‖ ≤ b q := by
    filter_upwards [hDom] with t ht
    filter_upwards [ht] with q hq
    exact (Real.norm_of_nonneg (sq_nonneg _)).trans_le hq
  have hPoint : ∀ᵐ q ∂m, Tendsto (fun t => D t q) (𝓝 t₀) (𝓝 0) := by
    filter_upwards [hTime] with q hq
    have hCont : ContinuousAt (fun t => D t q) t₀ := (hq.sub continuousAt_const).norm.pow 2
    simpa only [D,sub_self,norm_zero,zero_pow (by norm_num : (2 : ℕ) ≠ 0)] using hCont.tendsto
  have hDLimit : Tendsto (fun t => ∫ q, D t q ∂m) (𝓝 t₀) (𝓝 0) := by
    simpa only [integral_zero] using tendsto_integral_filter_of_dominated_convergence (μ := m)
      (F := D) (f := fun _ : X => (0 : ℝ)) b (Eventually.of_forall hDMeas) hDom' hb hPoint
  have hSq (t : T) : ‖x t - x t₀‖^2 = ∫ q, D t q ∂m :=
    norm_L2_sub_sq_eq_integral _ _ _ _ (hRep t) (hRep t₀)
  have hT : Tendsto (fun t => ‖x t - x t₀‖^2) (𝓝 t₀) (𝓝 0) := by
    simpa only [hSq] using hDLimit
  have hNorm := Real.continuous_sqrt.continuousAt.tendsto.comp hT
  apply tendsto_iff_dist_tendsto_zero.mpr
  simpa only [Function.comp_def,Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero,dist_eq_norm] using hNorm

/-- Bounded pointwise continuous L² representatives with support in one
finite-measure set near the parameter give L² strong continuity there. -/
theorem continuousAt_L2_of_compact_dominated
    {t₀ : ℝ} (x : ℝ → Lp ℂ 2 m) (F : ℝ → X → ℂ)
    (hRep : ∀ t, ⇑(x t) =ᵐ[m] F t)
    (hMeas : ∀ t, AEStronglyMeasurable (F t) m)
    (hTime : ∀ q, ContinuousAt (fun t => F t q) t₀)
    (M : ℝ) (hBound : ∀ t q, ‖F t q‖ ≤ M)
    {K : Set X} (hK : MeasurableSet K) (hKFinite : m K ≠ ∞)
    (hKSupport : ∀ᶠ t in 𝓝 t₀, ∀ q ∉ K, F t q = 0)
    (hKSupport₀ : ∀ q ∉ K, F t₀ q = 0) :
    ContinuousAt x t₀ := by
  let b : X → ℝ := K.indicator (fun _ : X => (2 * M) ^ 2)
  have hbi : Integrable b m := (integrableOn_const hKFinite).integrable_indicator hK
  apply continuousAt_L2_of_dominated_square x F hRep hMeas (ae_of_all _ hTime) b hbi
  filter_upwards [hKSupport] with t ht
  apply ae_of_all
  intro q
  by_cases hq : q ∈ K
  · rw [show b q = (2 * M)^2 from indicator_of_mem hq _]
    apply pow_le_pow_left₀ (norm_nonneg _) _ 2
    exact (norm_sub_le _ _).trans (by linarith [hBound t q,hBound t₀ q])
  · rw [show b q = 0 from indicator_of_notMem hq _]
    simp [ht q hq,hKSupport₀ q hq]

end WP.V5.Spectral.SchulzeExact
