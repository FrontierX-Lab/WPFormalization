import Papers.WP.Proof.RandomGeometry.V5BCNative.Coefficients.ActualCellAnalyticGerm
import Papers.WP.Proof.RandomGeometry.V5BCNative.Coefficients.NativeSeriesEquation
import Papers.WP.Proof.RandomGeometry.V5BCNative.Coefficients.BoundedKernelUniqueness

/-! The genuine cell-series family is measurable, nonnegative, supported on the
native type domain and uniformly small in its initial disk. Its exact real
triangle equation is derived from the already proved nonnegative cell sum. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.BC.CoefficientRoot
open WP WP.Analysis Set Filter MeasureTheory
open scoped Topology ENNReal

def actualCellReal (x θ:ℝ) : ℝ := (actualCellGerm θ (x:ℂ)).re

lemma actual_coefficient_measurable (N:ℕ) : Measurable (fun θ:ℝ=>(treeCoefficient N θ).toReal) := by
  have he:WP.V5.BC.treeCoefficient N=treeCoefficient N:=funext (actual_treeCoefficient_dictionary N)
  rw [←he]
  exact ENNReal.measurable_toReal.comp (WP.V5.BC.measurable_treeCoefficient N)

lemma actualCellReal_measurable (x:ℝ) (hx:|x|<cellSeriesRadius) : Measurable (actualCellReal x) := by
  have he:actualCellReal x=fun θ:ℝ=>∑' N:ℕ,(treeCoefficient N θ).toReal*x^N:=
    funext (fun θ=>(actualCellGerm_real_hasSum θ x hx).tsum_eq.symm)
  rw [he]
  exact Measurable.tsum (fun N=>(actual_coefficient_measurable N).mul measurable_const)

lemma actualCellReal_nonneg (x θ:ℝ) (hx:0 ≤ x) (hxR:x<cellSeriesRadius) : 0 ≤ actualCellReal x θ := by
  rw [actualCellReal,←(actualCellGerm_real_hasSum θ x (by rw [abs_of_nonneg hx];exact hxR)).tsum_eq]
  exact tsum_nonneg (fun N=>mul_nonneg ENNReal.toReal_nonneg (pow_nonneg hx N))

lemma native_cellMeasure_invalid (θ:ℝ) (hθ:θ∉Ico (0:ℝ) Real.pi) (s:Shape) : cellMeasure θ s=0 := by
  unfold cellMeasure
  have hs:{z:Coordinates s | Admissible θ s z}=∅:=by
    ext z
    simp only [mem_ofPred_eq,mem_empty_iff_false,iff_false]
    intro hz
    cases s with
    | nil => exact hθ hz
    | node u l r => cases u;exact hθ ⟨hz.1,hz.2.1⟩
  rw [hs,Measure.restrict_empty]

lemma native_coefficient_invalid (θ:ℝ) (hθ:θ∉Ico (0:ℝ) Real.pi) (N:ℕ) : treeCoefficient N θ=0 := by
  simp [treeCoefficient,native_cellMeasure_invalid θ hθ]

lemma actualCellReal_zero_outside (x:ℝ) (hx:|x|<cellSeriesRadius) (θ:ℝ)
    (hθ:θ∉Ico (0:ℝ) Real.pi) : actualCellReal x θ=0 := by
  have hs:=actualCellGerm_real_hasSum θ x hx
  simp only [native_coefficient_invalid θ hθ,ENNReal.toReal_zero,zero_mul] at hs
  exact (hasSum_zero.unique hs).symm

lemma actualCellReal_uniform_bound (x:ℝ) (hx:0 ≤ x) (hxR:x<cellSeriesRadius)
    (hSmall:4*Real.pi^2*x ≤ 1/2) (θ:ℝ) : actualCellReal x θ ≤ 2*x := by
  have hs:=actualCellGerm_real_hasSum θ x (by rw [abs_of_nonneg hx];exact hxR)
  have htail:HasSum (fun n:ℕ=>(treeCoefficient (n+1) θ).toReal*x^(n+1)) (actualCellReal x θ) := by
    have h:=(hasSum_nat_add_iff' 1).mpr hs
    simpa only [actualCellReal,Finset.sum_range_one,native_coefficient_zero,ENNReal.toReal_zero,zero_mul,sub_zero] using h
  have hgeo:HasSum (fun n:ℕ=>x*(1/2:ℝ)^n) (2*x) := by
    convert (hasSum_geometric_of_norm_lt_one (by norm_num : ‖(1/2:ℝ)‖<1)).mul_left x using 1;norm_num [mul_comm]
  apply hasSum_le _ htail hgeo
  intro n
  calc
    _ ≤ (4*Real.pi^2)^n*x^(n+1):=mul_le_mul_of_nonneg_right
      (actual_coefficient_real_exponential_bound n θ) (pow_nonneg hx _)
    _ = x*(4*Real.pi^2*x)^n :=by rw [mul_pow,pow_succ];ring
    _ ≤ x*(1/2:ℝ)^n:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hSmall n) hx

lemma actualCellReal_abs_bound (x:ℝ) (hx:0 ≤ x) (hxR:x<cellSeriesRadius)
    (hSmall:4*Real.pi^2*x ≤ 1/2) (θ:ℝ) : |actualCellReal x θ| ≤ 2*x := by
  rw [abs_of_nonneg (actualCellReal_nonneg x θ hx hxR)]
  exact actualCellReal_uniform_bound x hx hxR hSmall θ

lemma actualCellReal_equation (x:ℝ) (hx:0 ≤ x) (hxR:x<cellSeriesRadius)
    (θ:ℝ) (hθ:θ ∈ Ico 0 Real.pi) :
    actualCellReal x θ=x+boxedOperator (actualCellReal x) θ := by
  have h:=actual_treeSeries_integral_equation x θ hθ
  have hsum:∀ t:ℝ,ENNReal.ofReal (actualCellReal x t)=treeSeries x t:=
    fun t=>actualCellGerm_native_series t x hx hxR
  simp_rw [←hsum] at h
  have he:(fun p:AnglePair=>if θ<p.1+p.2 ∧ p.1+p.2<Real.pi then
      ENNReal.ofReal (actualCellReal x p.1)*ENNReal.ofReal (actualCellReal x p.2) else 0)=
      fun p:AnglePair=>ENNReal.ofReal (realKernel (actualCellReal x) θ p) := by
    funext p
    unfold realKernel
    split_ifs
    · rw [ENNReal.ofReal_mul (actualCellReal_nonneg x p.1 hx hxR)]
    · rw [ENNReal.ofReal_zero]
  rw [he] at h
  have hfin:(∫⁻ p:AnglePair,ENNReal.ofReal (realKernel (actualCellReal x) θ p))≠∞:=by
    intro ht
    rw [ht,add_top] at h
    exact ENNReal.ofReal_ne_top h
  have hr:=congrArg ENNReal.toReal h
  rw [ENNReal.toReal_ofReal (actualCellReal_nonneg x θ hx hxR),
    ENNReal.toReal_add ENNReal.ofReal_ne_top hfin,ENNReal.toReal_ofReal hx] at hr
  have hnonneg:∀ p:AnglePair,0 ≤ realKernel (actualCellReal x) θ p:=by
    intro p
    unfold realKernel
    split_ifs
    · exact mul_nonneg (actualCellReal_nonneg x p.1 hx hxR) (actualCellReal_nonneg x p.2 hx hxR)
    · exact le_refl 0
  have hm:=realKernel_measurable (actualCellReal x)
    (actualCellReal_measurable x (by rw [abs_of_nonneg hx];exact hxR)) θ
  rw [←integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hnonneg) hm.aestronglyMeasurable] at hr
  rw [boxedOperator_eq_full (actualCellReal x)
    (actualCellReal_zero_outside x (by rw [abs_of_nonneg hx];exact hxR)) θ]
  exact hr

end WP.V5.Brownian.BC.CoefficientRoot
