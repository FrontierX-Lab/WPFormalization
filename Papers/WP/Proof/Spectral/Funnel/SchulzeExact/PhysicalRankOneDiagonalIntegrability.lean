import Papers.WP.Proof.Spectral.ActualLaplacian.LocalRellich.UpperHalfPlaneL2Area
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.l2Space

/-! The pointwise diagonal of an absolutely summable physical rank-one
series has a globally integrable representative on the true area space. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open MeasureTheory InnerProductSpace Filter ENNReal NNReal
open WP.V5.Task2.CriticalMoving.ActualOperator
open scoped ENNReal

namespace WP.V5.Spectral.SchulzeExact

variable {X I : Type*} [MeasurableSpace X] [Countable I]

private theorem lp_rankOne_integral_norm_majorant (μ : Measure X) (a b : Lp ℂ 2 μ) :
    (∫ x, ‖inner ℂ (b x) (a x)‖ ∂μ) ≤ (‖b‖ ^ 2 + ‖a‖ ^ 2) / 2 := by
  have hSqA := (Lp.memLp a).integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
  have hSqB := (Lp.memLp b).integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
  have hA : (∫ x, ‖a x‖ ^ 2 ∂μ) = ‖a‖ ^ 2 := by
    simpa only [Lp.toLp_coeFn] using (complexLp_norm_sq_eq_integral (Lp.memLp a)).symm
  have hB : (∫ x, ‖b x‖ ^ 2 ∂μ) = ‖b‖ ^ 2 := by
    simpa only [Lp.toLp_coeFn] using (complexLp_norm_sq_eq_integral (Lp.memLp b)).symm
  rw [← hA,← hB,← integral_add hSqB hSqA,← integral_div]
  apply integral_mono (L2.integrable_inner b a).norm ((hSqB.add hSqA).div_const 2)
  intro x
  change ‖inner ℂ (b x) (a x)‖ ≤ (‖b x‖ ^ 2 + ‖a x‖ ^ 2) / 2
  exact (norm_inner_le_norm (b x) (a x)).trans (by nlinarith only [sq_nonneg (‖b x‖-‖a x‖)])

/-- The true rank-one diagonal is integrable and its integral on
every measured subset is the sum of the corresponding inner products. -/
theorem physical_rankOne_diagonal_integrable
    (μ : Measure X) (a b : I → Lp ℂ 2 μ)
    (ha : Summable (fun i => ‖a i‖ ^ 2)) (hb : Summable (fun i => ‖b i‖ ^ 2)) :
    let P (i : I) (x : X) := inner ℂ (b i x) (a i x)
    let G (x : X) := ∑' i, P i x
    Integrable G μ ∧ ∀ C : Set X, HasSum (fun i => ∫ x in C,P i x ∂μ) (∫ x in C,G x ∂μ) := by
  intro P G
  have hP (i : I) : Integrable (P i) μ := L2.integrable_inner (b i) (a i)
  have hS : Summable (fun i => ∫ x, ‖P i x‖ ∂μ) :=
    ((hb.add ha).div_const 2).of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
      (fun i => lp_rankOne_integral_norm_majorant μ (a i) (b i))
  have hL (i : I) : (∫⁻ x, ‖P i x‖ₑ ∂μ) = ‖∫ x, ‖P i x‖ ∂μ‖ₑ := by
    dsimp [enorm]
    rw [lintegral_coe_eq_integral _ (hP i).norm,coe_nnreal_eq,coe_nnnorm,
      Real.norm_of_nonneg (integral_nonneg fun x => norm_nonneg (P i x))]
    simp only [coe_nnnorm]
  have hFinite : (∑' i, ∫⁻ x, ‖P i x‖ₑ ∂μ) ≠ ∞ := by
    simp_rw [hL]
    exact (tsum_enorm_ne_top_iff_summable_norm.mpr hS.abs)
  have hMeas : AEStronglyMeasurable G μ :=
    (AEMeasurable.tsum (fun i => (hP i).aemeasurable)).aestronglyMeasurable
  have hGI : Integrable G μ := ⟨hMeas,by
    apply lt_of_le_of_lt (lintegral_mono (fun x => enorm_tsum_le_tsum_enorm)) _
    rw [lintegral_tsum (fun i => (hP i).aemeasurable.enorm)]
    exact hFinite.lt_top⟩
  refine ⟨hGI,fun C => ?_⟩
  have hCS : Summable (fun i => ∫ x in C, ‖P i x‖ ∂μ) := by
    refine hS.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) (fun i => ?_)
    exact integral_mono_measure Measure.restrict_le_self
      (Eventually.of_forall fun _ => norm_nonneg _) (hP i).norm
  exact hasSum_integral_of_summable_integral_norm (fun i => (hP i).integrableOn) hCS

omit [Countable I] in
/-- Two square-summable rows over the same Hilbert basis yield an
absolutely convergent rank-one series for their composition. -/
theorem physical_rectangular_end_rankOne_series {F H : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (e : HilbertBasis I ℂ F) (K L : F →L[ℂ] H)
    (hK : Summable (fun i => ‖K (e i)‖ ^ 2))
    (hL : Summable (fun i => ‖L (e i)‖ ^ 2)) :
    let A (i : I) := rankOne ℂ (K (e i)) (L (e i))
    Summable (fun i => ‖A i‖) ∧ HasSum A (K.comp L.adjoint) := by
  dsimp only
  let A (i : I) := rankOne ℂ (K (e i)) (L (e i))
  have hS : Summable (fun i => ‖A i‖) := by
    refine ((hK.add hL).div_const 2).of_nonneg_of_le (fun _ => norm_nonneg _) fun i => ?_
    rw [show ‖A i‖ = ‖K (e i)‖ * ‖L (e i)‖ by simp only [A,norm_rankOne]]
    nlinarith only [sq_nonneg (‖K (e i)‖ - ‖L (e i)‖)]
  refine ⟨hS,?_⟩
  convert hS.of_norm.hasSum using 1
  apply ContinuousLinearMap.ext
  intro x
  let ev := (ContinuousLinearMap.apply ℂ H) x
  have hEval := ev.hasSum hS.of_norm.hasSum
  have hExpand := K.hasSum (e.hasSum_repr (L.adjoint x))
  have hPoint : HasSum (fun i => A i x) (K (L.adjoint x)) := by
    simpa only [A,map_smul,e.repr_apply_apply,rankOne_apply,L.adjoint_inner_right] using hExpand
  exact hPoint.unique hEval

end WP.V5.Spectral.SchulzeExact
