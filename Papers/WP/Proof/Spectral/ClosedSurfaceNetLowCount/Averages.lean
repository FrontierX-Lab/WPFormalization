import Papers.WP.Proof.Spectral.ClosedSurfaceNetLowCount.Packing
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

noncomputable section
set_option autoImplicit false
open Set Metric MeasureTheory
open scoped NNReal ENNReal Topology
namespace WP.V5.Spectral.NetLowCount
variable {M : Type*} [MetricSpace M] [CompactSpace M]
  [MeasurableSpace M] [BorelSpace M] (mu : Measure M) [IsFiniteMeasure mu]

theorem continuous_integrable (f : C(M,ℝ)) : Integrable f mu := by
  simpa only [integrableOn_univ] using
    f.continuous.continuousOn.integrableOn_compact (isCompact_univ : IsCompact (univ : Set M))

def ballMean (r : ℝ≥0) (c : M) (f : C(M,ℝ)) : ℝ :=
  (mu (ball c (r:ℝ))).toReal⁻¹ * ∫ x in ball c (r:ℝ), f x ∂mu

/-- The actual local averages P of the paper, linear on continuous functions.
No spectral injection or Rayleigh estimate is an input field. -/
def ballAverages (r : ℝ≥0) : C(M,ℝ) →ₗ[ℝ] (netSet (M:=M) r → ℝ) where
  toFun f c := ballMean mu r c.val f
  map_add' f g := by
    funext c
    unfold ballMean
    simp only [ContinuousMap.coe_add,Pi.add_apply]
    rw [integral_add (continuous_integrable mu f).integrableOn
      (continuous_integrable mu g).integrableOn]
    ring
  map_smul' a f := by
    funext c
    unfold ballMean
    simp only [ContinuousMap.coe_smul,Pi.smul_apply,smul_eq_mul]
    rw [integral_const_mul, RingHom.id_apply]
    ring

/-- Exact variance expansion on the SAME original ball/measure. -/
theorem ball_variance_expansion (r : ℝ≥0) (c : M) (f : C(M,ℝ)) (z : ℝ) :
    (∫ x in ball c (r:ℝ), (f x-z)^2 ∂mu) =
      (∫ x in ball c (r:ℝ), (f x)^2 ∂mu) -
        2*z*(∫ x in ball c (r:ℝ), f x ∂mu) +
        (mu (ball c (r:ℝ))).toReal*z^2 := by
  have hf2 : IntegrableOn (fun x => (f x)^2) (ball c (r:ℝ)) mu := by
    have hh : Continuous (fun x => (f x)^2) := f.continuous.pow 2
    exact (continuous_integrable mu ⟨_,hh⟩).integrableOn
  have hf : IntegrableOn (fun x => f x) (ball c (r:ℝ)) mu :=
    (continuous_integrable mu f).integrableOn
  calc
    _ = ∫ x in ball c (r:ℝ), ((f x)^2-2*z*f x)+z^2 ∂mu := by
      apply integral_congr_ae
      exact ae_of_all _ fun _ => by ring
    _ = ((∫ x in ball c (r:ℝ), (f x)^2-2*z*f x ∂mu))+
        ∫ _x in ball c (r:ℝ), z^2 ∂mu :=
      integral_add (by
        apply (hf2.sub (hf.const_mul (2*z))).integrable.congr
        exact ae_of_all _ fun _ => rfl)
        (integrable_const _)
    _ = _ := by
      rw [integral_sub hf2 (hf.const_mul (2*z)),integral_const_mul]
      simp only [integral_const,smul_eq_mul,measureReal_def,Measure.restrict_apply_univ]

/-- Jensen/Cauchy--Schwarz for the actual ball mean, obtained from its
nonnegative variance. This keeps the original positive physical ball mass. -/
theorem ball_mean_deviation_sq_le (r : ℝ≥0) (c : M) (f : C(M,ℝ))
    (hmass : 0 < (mu (ball c (r:ℝ))).toReal) (z : ℝ) :
    (mu (ball c (r:ℝ))).toReal * (ballMean mu r c f-z)^2 ≤
      ∫ x in ball c (r:ℝ), (f x-z)^2 ∂mu := by
  have hvar : 0 ≤ ∫ x in ball c (r:ℝ), (f x-ballMean mu r c f)^2 ∂mu :=
    integral_nonneg (fun x => sq_nonneg (f x-ballMean mu r c f))
  rw [ball_variance_expansion mu r c f (ballMean mu r c f)] at hvar
  rw [ball_variance_expansion mu r c f z]
  have hid : (mu (ball c (r:ℝ))).toReal * ballMean mu r c f =
      ∫ x in ball c (r:ℝ), f x ∂mu := by
    unfold ballMean
    field_simp
  rw [←hid] at hvar ⊢
  nlinarith

/-- Exact second-moment/variance splitting, preserving the actual mean. -/
theorem ball_second_moment_eq (r : ℝ≥0) (c : M) (f : C(M,ℝ))
    (hmass : 0 < (mu (ball c (r:ℝ))).toReal) :
    (∫ x in ball c (r:ℝ), (f x)^2 ∂mu) =
      (∫ x in ball c (r:ℝ), (f x-ballMean mu r c f)^2 ∂mu) +
        (mu (ball c (r:ℝ))).toReal*(ballMean mu r c f)^2 := by
  rw [ball_variance_expansion mu r c f (ballMean mu r c f)]
  have hid : (mu (ball c (r:ℝ))).toReal * ballMean mu r c f =
      ∫ x in ball c (r:ℝ), f x ∂mu := by
    unfold ballMean
    field_simp
  rw [←hid]
  ring

/- The actual averaging operator preserves the unique constant mode. -/
omit [CompactSpace M] [BorelSpace M] [IsFiniteMeasure mu] in
theorem ballMean_one (r : ℝ≥0) (c : M)
    (hmass : 0 < (mu (ball c (r:ℝ))).toReal) :
    ballMean mu r c (ContinuousMap.const M (1:ℝ)) = 1 := by
  unfold ballMean
  simp only [ContinuousMap.const_apply,integral_const,smul_eq_mul,
    measureReal_def,Measure.restrict_apply_univ,mul_one]
  exact inv_mul_cancel₀ hmass.ne'

end WP.V5.Spectral.NetLowCount
