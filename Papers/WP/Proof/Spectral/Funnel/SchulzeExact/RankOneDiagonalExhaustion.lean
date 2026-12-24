import Papers.WP.Proof.Spectral.Huang.AmbientSource.RankOneDiagonalTrace
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Signed trace-class original model comparisons read their diagonal by
one exhaustion of the complete physical area space. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory InnerProductSpace
open scoped Topology

namespace WP.V5.Spectral.SchulzeExact

open WP.V5.AmbientSpectral

private theorem norm_restrict_toLp_le {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (C : Set X) (f : Lp ℂ 2 μ) :
    ‖((Lp.memLp f).restrict C).toLp f‖ ≤ ‖f‖ := by
  rw [Lp.norm_def,Lp.norm_def,eLpNorm_congr_ae ((Lp.memLp f).restrict C).coeFn_toLp]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) (eLpNorm_mono_measure f Measure.restrict_le_self)

/-- The local physical diagonal readouts on compact windows give the
full signed trace, including noncompact complete elementary ends. -/
theorem rankOne_measured_diagonal_from_exhaustion {X I : Type*} [MeasurableSpace X]
    (μ : Measure X) (e : HilbertBasis I ℂ (Lp ℂ 2 μ))
    (a b : I → Lp ℂ 2 μ) (A : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)
    (hN : Summable (fun i => ‖rankOne ℂ (a i) (b i)‖))
    (hA : HasSum (fun i => rankOne ℂ (a i) (b i)) A)
    (C : ℕ → Set X) (hC : ∀ n, MeasurableSet (C n)) (hMono : Monotone C)
    (hCover : ⋃ n, C n = univ) (k : X → ℂ) (hk : Integrable k μ)
    (hDiag : ∀ n, (∫ x in C n, k x ∂μ) =
      ∑' i, ∫ x in C n, inner ℂ (b i x) (a i x) ∂μ) :
    HasSum (fun i => inner ℂ (e i) (A (e i))) (∫ x, k x ∂μ) := by
  let F (n : ℕ) (i : I) := ∫ x in C n, inner ℂ (b i x) (a i x) ∂μ
  have hTerm (n : ℕ) (i : I) : ‖F n i‖ ≤ ‖a i‖ * ‖b i‖ := by
    let a' := ((Lp.memLp (a i)).restrict (C n)).toLp (a i)
    let b' := ((Lp.memLp (b i)).restrict (C n)).toLp (b i)
    have hEq : F n i = inner ℂ b' a' := by
      rw [MeasureTheory.L2.inner_def]
      apply integral_congr_ae
      filter_upwards [((Lp.memLp (a i)).restrict (C n)).coeFn_toLp,
        ((Lp.memLp (b i)).restrict (C n)).coeFn_toLp] with x ha hb
      change inner ℂ (b i x) (a i x) = inner ℂ (b' x) (a' x)
      rw [show a' x = a i x from ha,show b' x = b i x from hb]
    rw [hEq,mul_comm]
    exact (norm_inner_le_norm b' a').trans (mul_le_mul
      (norm_restrict_toLp_le μ (C n) (b i)) (norm_restrict_toLp_le μ (C n) (a i))
      (norm_nonneg _) (norm_nonneg _))
  have hF (i : I) : Tendsto (fun n => F n i) atTop (𝓝 (inner ℂ (b i) (a i))) := by
    have hInt : IntegrableOn (fun x => inner ℂ (b i x) (a i x)) (⋃ n, C n) μ :=
      (MeasureTheory.L2.integrable_inner (𝕜 := ℂ) (b i) (a i)).integrableOn
    simpa only [F,hCover,Measure.restrict_univ,MeasureTheory.L2.inner_def] using
      tendsto_setIntegral_of_monotone hC hMono hInt
  have hN' : Summable (fun i => ‖a i‖ * ‖b i‖) := by simpa only [norm_rankOne] using hN
  have hTrace := tendsto_tsum_of_dominated_convergence hN' hF
    (Eventually.of_forall hTerm)
  have hK : Tendsto (fun n => ∫ x in C n, k x ∂μ) atTop (𝓝 (∫ x, k x ∂μ)) := by
    simpa only [hCover,Measure.restrict_univ] using
      (tendsto_setIntegral_of_monotone hC hMono hk.integrableOn)
  simp only [hDiag] at hK
  have hVal : (∑' i, inner ℂ (b i) (a i)) = ∫ x, k x ∂μ := tendsto_nhds_unique hTrace hK
  rw [← hVal]
  exact (rankOne_series_diagonal_trace a b A hN hA e).2

end WP.V5.Spectral.SchulzeExact
