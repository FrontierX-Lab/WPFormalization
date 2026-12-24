import Papers.WP.Proof.Spectral.Funnel.Energy.ClosedFunnelCut
import Papers.WP.Proof.Spectral.V5FiniteAreaSpectralStatements
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-! The exact constant-mode correction on the original finite-area complete
quotient. The coefficient is controlled by the actual support area. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Spectral.FunnelModes

open MeasureTheory Set
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.PartialSpectral
open scoped UpperHalfPlane MatrixGroups ENNReal InnerProductSpace

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  [IsFiniteMeasure (ActualPDE.surfaceArea Γ)]

private theorem actual_oneL2_norm (A : Set (ActualPDE.Surface Γ)) (hA : MeasurableSet A) :
    ‖indicatorConstLp (μ := ActualPDE.surfaceArea Γ) 2 hA (measure_ne_top _ _) (1 : ℂ)‖ =
      Real.sqrt ((ActualPDE.surfaceArea Γ).real A) := by
  rw [norm_indicatorConstLp (by norm_num) (by norm_num), norm_one, one_mul,
    Real.sqrt_eq_rpow]
  norm_num

/-- The physical cutoff can be centered in the actual operator domain. The
same coefficient controls its norm change and the change in residual. -/
theorem actual_explicit_centered_graph_pair_error
    (hGraph : GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))
    (w d : ActualOperator.H Γ)
    (hPair : (w,d) ∈ ActualOperator.closedDifferentialGraph Γ)
    (S : Set (ActualPDE.Surface Γ)) (hS : MeasurableSet S)
    (hSupport : ∀ᵐ x ∂ActualPDE.surfaceArea Γ, x ∉ S → w x = 0)
    (hArea : 0 < (ActualPDE.surfaceArea Γ).real univ) (β : ℝ) :
    let c₀ := ActualOperator.oneL2 Γ
    let v := w - (inner ℂ c₀ w / (‖c₀‖ : ℂ)^2) • c₀
    v ∈ ActualOperator.meanZero Γ ∧
      (v,d) ∈ ActualOperator.closedDifferentialGraph Γ ∧
      ‖v-w‖ ≤ Real.sqrt ((ActualPDE.surfaceArea Γ).real S /
        (ActualPDE.surfaceArea Γ).real univ) * ‖w‖ ∧
      ‖d - β • v‖ ≤ ‖d - β • w‖ + |β| *
        (Real.sqrt ((ActualPDE.surfaceArea Γ).real S /
          (ActualPDE.surfaceArea Γ).real univ) * ‖w‖) := by
  let μ := ActualPDE.surfaceArea Γ
  let c₀ := ActualOperator.oneL2 Γ
  let cS := indicatorConstLp (μ := μ) 2 hS (measure_ne_top _ _) (1 : ℂ)
  have hc₀ : c₀ = indicatorConstLp (μ := μ) 2 MeasurableSet.univ (measure_ne_top _ _) (1 : ℂ) := by
    apply Lp.ext
    have hc := MemLp.coeFn_toLp (memLp_const (μ := μ) (p := 2) (1 : ℂ))
    have hI : ⇑(indicatorConstLp (μ := μ) 2 MeasurableSet.univ (measure_ne_top _ _) (1 : ℂ)) =ᵐ[μ]
        Set.univ.indicator (fun _ : ActualPDE.Surface Γ => (1 : ℂ)) := indicatorConstLp_coeFn
    exact hc.trans (by simpa only [indicator_univ] using hI.symm)
  have hNorm₀ : ‖c₀‖ = Real.sqrt (μ.real univ) := hc₀ ▸ actual_oneL2_norm Γ univ MeasurableSet.univ
  have hNormS : ‖cS‖ = Real.sqrt (μ.real S) := actual_oneL2_norm Γ S hS
  have hNorm₀pos : 0 < ‖c₀‖ := hNorm₀.symm ▸ Real.sqrt_pos.2 hArea
  have hInner : inner ℂ c₀ w = inner ℂ cS w := by
    simp only [L2.inner_def,cS]
    apply integral_congr_ae
    have hI : ⇑(indicatorConstLp (μ := μ) 2 hS (measure_ne_top _ _) (1 : ℂ)) =ᵐ[μ]
        S.indicator (fun _ : ActualPDE.Surface Γ => (1 : ℂ)) := indicatorConstLp_coeFn
    have hC : ⇑c₀ =ᵐ[μ] fun _ : ActualPDE.Surface Γ => (1 : ℂ) := MemLp.coeFn_toLp (memLp_const _)
    filter_upwards [hSupport,hI,hC] with x hx hI hC
    by_cases h : x ∈ S
    · rw [hC,hI,indicator_of_mem h]
    · rw [hx h,inner_zero_right,inner_zero_right]
  let a : ℂ := inner ℂ c₀ w / ((‖c₀‖ : ℂ)^2)
  let v := w - a • c₀
  have hNorm : ‖a • c₀‖ ≤ Real.sqrt (μ.real S / μ.real univ) * ‖w‖ := by
    have hInnerNorm := norm_inner_le_norm (𝕜 := ℂ) cS w
    have hScalar : ‖a • c₀‖ = ‖inner ℂ c₀ w‖ / ‖c₀‖ := by
      rw [norm_smul]
      dsimp only [a]
      rw [norm_div,norm_pow,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _)]
      field_simp
    rw [hScalar,hInner,hNorm₀,Real.sqrt_div (measureReal_nonneg)]
    calc
      _ ≤ (‖cS‖ * ‖w‖) / Real.sqrt (μ.real univ) :=
        div_le_div_of_nonneg_right hInnerNorm (Real.sqrt_nonneg _)
      _ = _ := by rw [hNormS]; ring
  have hV : v ∈ ActualOperator.meanZero Γ := by
    apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
    change inner ℂ c₀ (w - a • c₀) = 0
    rw [inner_sub_right,inner_smul_right,inner_self_eq_norm_sq_to_K]
    have hn : (‖c₀‖ : ℂ) ≠ 0 := by exact_mod_cast hNorm₀pos.ne'
    have hn2 : ((‖c₀‖ : ℂ) ^ (2 : ℕ)) ≠ 0 := pow_ne_zero 2 hn
    have he := div_mul_cancel₀ (inner ℂ c₀ w) hn2
    dsimp only [a]
    exact sub_eq_zero.mpr he.symm
  have hC0 : (c₀,0) ∈ ActualOperator.closedDifferentialGraph Γ := by
    have h := actual_laplacian_graph_of_eigenvector Γ hGraph 0 c₀ (by
      rw [ActualOperator.zero_eigenspace_eq_constants Γ hGraph]
      exact Submodule.subset_span (mem_singleton _))
    simpa only [zero_smul] using h
  have hGraphV : (v,d) ∈ ActualOperator.closedDifferentialGraph Γ := by
    have h := Submodule.sub_mem _ hPair (Submodule.smul_mem _ a hC0)
    simpa only [Prod.smul_mk,smul_zero,Prod.mk_sub_mk,sub_zero] using h
  refine ⟨hV,hGraphV,?_,?_⟩
  · change ‖w-a • c₀-w‖ ≤ _
    rw [sub_sub_cancel_left,norm_neg]
    exact hNorm
  · have hEq : d - β • v = (d - β • w) + β • (a • c₀) := by
      dsimp only [v]
      rw [smul_sub]
      abel
    rw [hEq]
    calc
      _ ≤ ‖d - β • w‖ + ‖β • (a • c₀)‖ := norm_add_le _ _
      _ ≤ _ := by
        rw [norm_smul,Real.norm_eq_abs]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hNorm (abs_nonneg β))

/-- The existential form of the actual constant-mode correction. -/
theorem actual_centered_graph_pair_error
    (hGraph : GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))
    (w d : ActualOperator.H Γ)
    (hPair : (w,d) ∈ ActualOperator.closedDifferentialGraph Γ)
    (S : Set (ActualPDE.Surface Γ)) (hS : MeasurableSet S)
    (hSupport : ∀ᵐ x ∂ActualPDE.surfaceArea Γ, x ∉ S → w x = 0)
    (hArea : 0 < (ActualPDE.surfaceArea Γ).real univ) (β : ℝ) :
    ∃ v ∈ ActualOperator.meanZero Γ,
      (v,d) ∈ ActualOperator.closedDifferentialGraph Γ ∧
      ‖v-w‖ ≤ Real.sqrt ((ActualPDE.surfaceArea Γ).real S /
        (ActualPDE.surfaceArea Γ).real univ) * ‖w‖ ∧
      ‖d - β • v‖ ≤ ‖d - β • w‖ + |β| *
        (Real.sqrt ((ActualPDE.surfaceArea Γ).real S /
          (ActualPDE.surfaceArea Γ).real univ) * ‖w‖) := by
  let c₀ := ActualOperator.oneL2 Γ
  exact ⟨w - (inner ℂ c₀ w / (‖c₀‖ : ℂ)^2) • c₀,
    actual_explicit_centered_graph_pair_error Γ hGraph w d hPair S hS hSupport hArea β⟩

end WP.V5.Spectral.FunnelModes
