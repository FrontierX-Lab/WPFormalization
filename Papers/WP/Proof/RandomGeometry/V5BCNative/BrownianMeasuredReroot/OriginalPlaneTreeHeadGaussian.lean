import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalFiniteSnakeDistanceLimit
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! The actual unit snake head is a mixture of centered Gaussian finite-dimensional
readouts. Variance nonnegativity is needed only on the lifetime law's support. -/

noncomputable section
set_option autoImplicit false

open MeasureTheory ProbabilityTheory
open scoped unitInterval RealInnerProductSpace

namespace WP.V5.Brownian.MeasuredReroot

open WP.V5.Brownian.TangentCoding

namespace HeadProjection

private abbrev Path := C(ℝ, ℝ)
private abbrev kernel (e : FiniteSnakeHolderLifetime 1) :=
  finiteSnakeRealLabelKernel zero_le_one e

variable {k : ℕ} (t : Fin k → I) (c : Fin k → ℝ) (e : FiniteSnakeHolderLifetime 1)

private def read (z : Path) : ℝ := ∑ i, c i * z (t i : ℝ)

private theorem read_gaussian : HasGaussianLaw (read t c) (kernel e) := by
  classical
  let S := Finset.univ.image t
  let proj (i : Fin k) : (S → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj ⟨t i, Finset.mem_image_of_mem t (Finset.mem_univ i)⟩
  let L := ∑ i, c i • proj i
  have h := (finiteSnakeRealLabelKernel_moments zero_le_one e).1.hasGaussianLaw S
  convert h.map L using 1
  funext z
  simp [read, L, proj]

private theorem read_lp (u : I) : MemLp (fun z : Path => z (u : ℝ)) 2 (kernel e) :=
  ((finiteSnakeRealLabelKernel_moments zero_le_one e).1.hasGaussianLaw_eval u).memLp_two

private theorem read_mean : (∫ z, read t c z ∂kernel e) = 0 := by
  unfold read
  rw [integral_finsetSum]
  · apply Finset.sum_eq_zero
    intro i _
    rw [integral_const_mul, (finiteSnakeRealLabelKernel_moments zero_le_one e).2.1 _
      (t i).property, mul_zero]
  intro i _
  exact ((read_lp e (t i)).integrable (by norm_num)).const_mul _

private theorem read_variance :
    Var[read t c; kernel e] =
      ∑ i, ∑ j, c i * c j * finiteLifetimeCovariance e.val (t i : ℝ) (t j : ℝ) := by
  rw [← covariance_self (read_gaussian t c e).aemeasurable]
  have h (i : Fin k) : MemLp (fun z : Path => c i * z (t i : ℝ)) 2 (kernel e) :=
    (read_lp e (t i)).const_mul _
  unfold read
  rw [covariance_fun_sum_fun_sum h h]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [covariance_const_mul_left, covariance_const_mul_right,
    (finiteSnakeRealLabelKernel_moments zero_le_one e).2.2 _ (t i).property _ (t j).property,
    mul_assoc]

private theorem read_char :
    (∫ z, Complex.exp (((read t c z : ℝ) : ℂ) * Complex.I) ∂kernel e) =
      Complex.exp ((- (∑ i, ∑ j, c i * c j *
        finiteLifetimeCovariance e.val (t i : ℝ) (t j : ℝ)) / 2 : ℝ) : ℂ) := by
  have hg := read_gaussian t c e
  have hc := hg.charFun_map_eq (1 : ℝ)
  rw [charFun_apply, integral_map hg.aemeasurable (by fun_prop)] at hc
  simp only [Real.inner_apply, mul_one, one_mul, read_mean, read_variance] at hc
  refine hc.trans ?_
  congr 1
  push_cast
  ring

end HeadProjection

open HeadProjection

theorem unitHeadLaw_variance_nonneg (k : ℕ) (t : Fin k → I) (c : Fin k → ℝ) :
    ∀ᵐ e : C(ℝ, ℝ) ∂normalizedExcursionRadialBridgeLaw.toMeasure,
      0 ≤ ∑ i, ∑ j, c i * c j * finiteLifetimeCovariance e (t i : ℝ) (t j : ℝ) := by
  filter_upwards [ae_holder_normalizedExcursionRadialBridgeLaw] with e he
  let E : FiniteSnakeHolderLifetime 1 := ⟨e, he⟩
  exact (variance_nonneg _ _).trans_eq (read_variance t c E)

theorem unitHeadLaw_linear_char (k : ℕ) (t : Fin k → I) (c : Fin k → ℝ) :
    (∫ x, Complex.exp (((∑ i, c i * x (t i) : ℝ) : ℂ) * Complex.I)
      ∂(unitHeadLaw : Measure C(I, ℝ))) =
    ∫ e : C(ℝ, ℝ), Complex.exp ((- (∑ i, ∑ j, c i * c j *
      finiteLifetimeCovariance e (t i : ℝ) (t j : ℝ)) / 2 : ℝ) : ℂ)
      ∂normalizedExcursionRadialBridgeLaw.toMeasure := by
  let ν := normalizedExcursionRadialBridgeLaw.toMeasure
  let κ := finiteSnakeLabelKernelOnPaths (zero_le_one : (0 : ℝ) ≤ 1)
  let f := fun x : C(I, ℝ) => Complex.exp (((∑ i, c i * x (t i) : ℝ) : ℂ) * Complex.I)
  have hf : Continuous f := by unfold f; fun_prop
  have hInt : Integrable (fun p => f (unitHead p)) (ν ⊗ₘ κ) := by
    refine Integrable.mono' (integrable_const (1 : ℝ))
      (hf.comp continuous_unitHead).aestronglyMeasurable ?_
    exact ae_of_all _ fun _ => (Complex.norm_exp_ofReal_mul_I _).le
  rw [unitHeadLaw, ProbabilityMeasure.toMeasure_map,
    integral_map continuous_unitHead.measurable.aemeasurable hf.aestronglyMeasurable]
  refine (Measure.integral_compProd hInt).trans ?_
  apply integral_congr_ae
  filter_upwards [ae_holder_normalizedExcursionRadialBridgeLaw] with e he
  let E : FiniteSnakeHolderLifetime 1 := ⟨e, he⟩
  change (∫ z, Complex.exp (((read t c z : ℝ) : ℂ) * Complex.I)
    ∂finiteSnakeLabelKernelOnPaths zero_le_one E.val) = _
  rw [finiteSnakeLabelKernelOnPaths_apply_of_valid]
  exact read_char t c E

end WP.V5.Brownian.MeasuredReroot
