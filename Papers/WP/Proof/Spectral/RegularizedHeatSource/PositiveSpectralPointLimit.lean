import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! The positive spectral expansion of a continuous kernel passes to
pointwise coefficient limits through the exact L² norm. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal

namespace WP.V5.Stage1.RegularizedHeat

/-- In the Hilbert-space limit, a pointwise spectral coefficient limit
retains both its square-integrability and the exact norm. -/
theorem memLp_limit_of_cauchy_spectral_rows
    {Z : Type*} [MeasurableSpace Z] (μ : Measure Z)
    (a : ℕ→Z→ℂ) (ha : ∀ n, MemLp (a n) 2 μ) (b : Z→ℂ)
    (hC : CauchySeq (fun n => (ha n).toLp (a n)))
    (hB : ∀ᵐ x ∂μ, Tendsto (fun n => a n x) atTop (𝓝 (b x))) :
    ∃ hb : MemLp b 2 μ,
      Tendsto (fun n => ‖(ha n).toLp (a n)‖^2) atTop (𝓝 (∫ x, ‖b x‖^2 ∂μ)) := by
  obtain ⟨g,hg⟩ := cauchySeq_tendsto_of_complete hC
  obtain ⟨l,hl,hSub⟩ := (tendstoInMeasure_of_tendsto_Lp hg).exists_seq_tendsto_ae
  have hRep : ∀ᵐ x ∂μ, ∀ n, (ha n).toLp (a n) x = a n x :=
    ae_all_iff.mpr fun n => (ha n).coeFn_toLp
  have hEq : (g : Z→ℂ) =ᵐ[μ] b := by
    filter_upwards [hB,hRep,hSub] with x hb he hs
    have hs' : Tendsto (fun n => a (l n) x) atTop (𝓝 (g x)) := by
      convert hs using 1
      ext n
      exact (he (l n)).symm
    exact tendsto_nhds_unique hs' (hb.comp hl.tendsto_atTop)
  refine ⟨(memLp_congr_ae hEq).mp (Lp.memLp g),?_⟩
  have hRead : ‖g‖^2 = ∫ x, ‖b x‖^2 ∂μ := by
    calc
      _ = (⟪g,g⟫_ℂ).re := norm_sq_eq_re_inner (𝕜:=ℂ) g
      _ = ∫ x, ‖g x‖^2 ∂μ := by
        rw [MeasureTheory.L2.inner_def]
        change Complex.reCLM (∫ x, ⟪g x,g x⟫_ℂ ∂μ) = _
        rw [←Complex.reCLM.integral_comp_comm (MeasureTheory.L2.integrable_inner g g)]
        apply integral_congr_ae
        exact ae_of_all _ fun x => (norm_sq_eq_re_inner (𝕜:=ℂ) (g x)).symm
      _ = _ := integral_congr_ae (hEq.mono fun x hx => congrArg (fun z : ℂ => ‖z‖^2) hx)
  rw [←hRead]
  exact hg.norm.pow 2

end WP.V5.Stage1.RegularizedHeat
