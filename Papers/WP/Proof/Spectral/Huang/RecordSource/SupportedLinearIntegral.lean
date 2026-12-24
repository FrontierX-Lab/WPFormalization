import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

noncomputable section
namespace WP.V5.Spectral.RecordsProof
open MeasureTheory Set Real

/-- Exact triangular majorant on the positive half-line. No constant-norm
replacement loses the factor one half or the true squared support radius. -/
theorem supported_linear_integral (f : ℝ → ℝ) (u C : ℝ) (hu : 0≤u) (_hC : 0≤C)
    (hf : Measurable f) (hzero : ∀x:ℝ,0<x → u<x → f x=0)
    (hbound : ∀x:ℝ,0<x → x≤u → |f x|≤C*x) :
    IntegrableOn f (Ioi 0) volume ∧ (∫x in Ioi 0,|f x|)≤C*u^2/2 := by
  let g : ℝ → ℝ := (Ioc 0 u).indicator (fun x=>C*x)
  have hi : IntegrableOn (fun x:ℝ=>C*x) (Ioc 0 u) volume :=
    ((continuous_const.mul continuous_id).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hg : Integrable g volume := hi.integrable_indicator measurableSet_Ioc
  have hdom : ∀x:ℝ,0<x → |f x|≤g x := by
    intro x hx
    by_cases hxu : x≤u
    · simpa only [g,indicator_of_mem (show x∈Ioc 0 u from ⟨hx,hxu⟩)] using hbound x hx hxu
    · rw [hzero x hx (lt_of_not_ge hxu),abs_zero]
      simp only [g,indicator_of_notMem (show x∉Ioc 0 u from fun h=>hxu h.2)]
      exact le_rfl
  have hfi : IntegrableOn f (Ioi 0) volume := hg.integrableOn.mono'
    hf.aestronglyMeasurable.restrict (ae_restrict_of_forall_mem measurableSet_Ioi hdom)
  have hint : (∫x in Ioi 0,g x)=C*u^2/2 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx=>by
      exact indicator_of_notMem (fun h : x∈Ioc 0 u => hx h.1) _)]
    rw [show g=(Ioc 0 u).indicator (fun x=>C*x) from rfl,integral_indicator measurableSet_Ioc]
    rw [←intervalIntegral.integral_of_le hu,intervalIntegral.integral_const_mul,integral_id]
    ring
  refine ⟨hfi,?_⟩
  rw [←hint]
  exact integral_mono_of_nonneg (ae_of_all _ fun x=>abs_nonneg (f x)) hg.integrableOn
    (ae_restrict_of_forall_mem measurableSet_Ioi hdom)
end WP.V5.Spectral.RecordsProof
