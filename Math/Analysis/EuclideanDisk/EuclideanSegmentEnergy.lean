import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff

namespace WP.Analysis

private theorem squared_average_le_average_sq {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] (hMass : μ.real univ = 1) (g : α → ℝ)
    (hG : Integrable g μ) (hG2 : Integrable (fun t => g t ^ 2) μ) :
    (∫ t, g t ∂μ) ^ 2 ≤ ∫ t, g t ^ 2 ∂μ := by
  let mean := ∫ t, g t ∂μ
  have hPoly : (fun t => (g t - mean) ^ 2) =
      (fun t => g t ^ 2) - (fun t => (2 * mean) * g t) + (fun _ => mean ^ 2) := by
    funext t
    change (g t - mean) ^ 2 = g t ^ 2 - (2 * mean) * g t + mean ^ 2
    ring
  have hPos : 0 ≤ ∫ t, (g t - mean) ^ 2 ∂μ := integral_nonneg fun t => sq_nonneg _
  rw [hPoly, integral_add' (hG2.sub (hG.const_mul (2 * mean))) (integrable_const (mean ^ 2)),
    integral_sub' hG2 (hG.const_mul _), integral_const_mul, integral_const,
    hMass, one_smul] at hPos
  change 0 ≤ (∫ t, g t ^ 2 ∂μ) - (2 * mean) * mean + mean ^ 2 at hPos
  change mean ^ 2 ≤ ∫ t, g t ^ 2 ∂μ
  nlinarith only [hPos]

/-- The real direction of the actual Euclidean segment, with its original
linear parameter from zero to one. -/
def affinePath {E : Type*} [AddCommGroup E] [Module ℝ E] (x y : E) (t : ℝ) : E :=
  x + t • (y - x)

/-- The square difference on the endpoints is controlled by the derivative
energy along the same Euclidean segment. -/
theorem squared_difference_le_segment_energy (f : ℂ → ℝ) (hf : ContDiff ℝ 1 f)
    (x y : ℂ) :
    (f y - f x) ^ 2 ≤ ‖y - x‖ ^ 2 *
      (∫ t in Ioc (0 : ℝ) 1, ‖fderiv ℝ f (affinePath x y t)‖ ^ 2) := by
  let F (t : ℝ) := f (affinePath x y t)
  let D (t : ℝ) := fderiv ℝ f (affinePath x y t) (y - x)
  let G (t : ℝ) := ‖fderiv ℝ f (affinePath x y t)‖ ^ 2
  have hLine (t : ℝ) : HasDerivAt (affinePath x y) (y - x) t := by
    have ht : HasDerivAt (fun s : ℝ => s) 1 t := hasDerivAt_id t
    change HasDerivAt (fun s : ℝ => x + s • (y - x)) (y - x) t
    simpa only [one_smul] using (ht.smul_const (y - x)).const_add x
  have hDeriv (t : ℝ) : HasDerivAt F (D t) t :=
    ((hf.differentiable (by norm_num) (affinePath x y t)).hasFDerivAt).comp_hasDerivAt t (hLine t)
  have hDF : Continuous (fun t : ℝ => fderiv ℝ f (affinePath x y t)) :=
    (hf.continuous_fderiv (by norm_num)).comp (continuous_const.add (continuous_id.smul continuous_const))
  have hD : Continuous D := hDF.clm_apply continuous_const
  have hG : Continuous G := hDF.norm.pow 2
  have hCompactD : IntegrableOn D (Ioc (0 : ℝ) 1) :=
    (hD.continuousOn.integrableOn_compact (isCompact_Icc (a := (0 : ℝ)) (b := 1))).mono_set Ioc_subset_Icc_self
  have hCompactD2 : IntegrableOn (fun t => D t ^ 2) (Ioc (0 : ℝ) 1) :=
    ((hD.pow 2).continuousOn.integrableOn_compact (isCompact_Icc (a := (0 : ℝ)) (b := 1))).mono_set Ioc_subset_Icc_self
  have hCompactG : IntegrableOn G (Ioc (0 : ℝ) 1) :=
    (hG.continuousOn.integrableOn_compact (isCompact_Icc (a := (0 : ℝ)) (b := 1))).mono_set Ioc_subset_Icc_self
  have hMass : (volume.restrict (Ioc (0 : ℝ) 1)).real univ = 1 := by
    simp [measureReal_def, Real.volume_Ioc]
  have hFTC : (∫ t in Ioc (0 : ℝ) 1, D t) = f y - f x := by
    rw [← intervalIntegral.integral_of_le zero_le_one]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hDeriv t)
      (hD.intervalIntegrable 0 1)]
    simp [F, affinePath]
  rw [← hFTC]
  refine (squared_average_le_average_sq hMass D hCompactD hCompactD2).trans ?_
  change (∫ t in Ioc (0 : ℝ) 1, D t ^ 2) ≤ ‖y - x‖ ^ 2 * ∫ t in Ioc (0 : ℝ) 1, G t
  rw [← integral_const_mul]
  apply integral_mono hCompactD2 (hCompactG.const_mul _)
  intro t
  have h := (fderiv ℝ f (affinePath x y t)).le_opNorm (y - x)
  change |D t| ≤ ‖fderiv ℝ f (affinePath x y t)‖ * ‖y - x‖ at h
  calc
    D t ^ 2 = |D t| ^ 2 := (sq_abs _).symm
    _ ≤ (‖fderiv ℝ f (affinePath x y t)‖ * ‖y - x‖) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) h 2
    _ = ‖y - x‖ ^ 2 * G t := by dsimp only [G]; ring

end WP.Analysis
