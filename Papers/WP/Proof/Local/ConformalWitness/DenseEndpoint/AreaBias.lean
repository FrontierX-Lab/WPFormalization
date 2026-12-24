import Papers.WP.Proof.Local.ConformalWitness.DenseEndpoint.RootDominationLimit
import Mathlib.Probability.Kernel.Composition.MeasureComp

/-! The area-biased barycenter algebra in (N.5). The law on surfaces is
weighted by their actual new total area before rooting. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace WP.V5.Local.ConformalWitness.DenseEndpoint

/-- Averaging the original pointwise comparison gives the exact bias
factor involving the expectation of modified area. The new root mixture
is the total-area-biased barycenter, represented by its unnormalized
volume kernel divided by the expected new area. -/
theorem original_root_barycenter_le_area_biased_barycenter
    {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (wp : ProbabilityMeasure Ω) (oldVolume newVolume : Kernel Ω X)
    (oldTotal coefficient error : ℝ≥0∞)
    {A : Set X} (hA : MeasurableSet A)
    (hPointwise : ∀ᵐ s ∂(wp : Measure Ω),
      oldTotal⁻¹ * oldVolume s A ≤ (oldTotal⁻¹ * coefficient) * newVolume s A + error) :
    let Z := ∫⁻ s, newVolume s univ ∂(wp : Measure Ω)
    Z ≠ 0 → Z ≠ ⊤ →
      (oldTotal⁻¹ • (oldVolume ∘ₘ (wp : Measure Ω))) A ≤
        ((oldTotal⁻¹ * coefficient) * Z) *
          ((Z⁻¹ • (newVolume ∘ₘ (wp : Measure Ω))) A) + error := by
  intro Z hZ hZfin
  have hOld : Measurable (fun s => oldVolume s A) := oldVolume.measurable_coe hA
  have hNew : Measurable (fun s => newVolume s A) := newVolume.measurable_coe hA
  have hScaleNew : Measurable (fun s => (oldTotal⁻¹ * coefficient) * newVolume s A) :=
    measurable_const.mul hNew
  have h := lintegral_mono_ae hPointwise
  rw [lintegral_const_mul _ hOld,
    lintegral_add_left hScaleNew (fun _ => error),
    lintegral_const_mul _ hNew,lintegral_const,measure_univ,mul_one] at h
  rw [Measure.smul_apply,Measure.smul_apply,Measure.bind_apply hA oldVolume.aemeasurable,
    Measure.bind_apply hA newVolume.aemeasurable]
  change oldTotal⁻¹ * (∫⁻ s, oldVolume s A ∂(wp : Measure Ω)) ≤
    ((oldTotal⁻¹ * coefficient) * Z) *
      (Z⁻¹ * (∫⁻ s, newVolume s A ∂(wp : Measure Ω))) + error
  rw [show ∀ T : ℝ≥0∞, ((oldTotal⁻¹ * coefficient) * Z) * (Z⁻¹ * T) =
    (oldTotal⁻¹ * coefficient) * T from fun T => calc
      _ = (oldTotal⁻¹ * coefficient) * (Z * Z⁻¹) * T := by ac_rfl
      _ = _ := by rw [ENNReal.mul_inv_cancel hZ hZfin,mul_one]]
  exact h

/-- The original root comparison and expected-area bound pass through
the actual normalization of the volume kernels, then to absolute
continuity for any simultaneous old/new weak limits. This allows the
original WP moduli carrier to vary with the number of cusps. -/
theorem old_root_limit_absolutelyContinuous_of_area_biased_kernels
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (Ω : ℕ → Type*) [∀ n : ℕ, MeasurableSpace (Ω n)]
    (wp : ∀ n, ProbabilityMeasure (Ω n)) (oldVolume newVolume : ∀ n, Kernel (Ω n) X)
    (oldTotal : ℕ → ℝ≥0∞) (newLaw oldLaw : ℕ → ProbabilityMeasure X)
    (newLimit oldLimit : ProbabilityMeasure X)
    [(newLimit : Measure X).OuterRegular] [(oldLimit : Measure X).InnerRegular]
    (hNew : Tendsto newLaw atTop (𝓝 newLimit)) (hOld : Tendsto oldLaw atTop (𝓝 oldLimit))
    (hOldLaw : ∀ n, (oldLaw n : Measure X) =
      (oldTotal n)⁻¹ • (oldVolume n ∘ₘ (wp n : Measure (Ω n))))
    (hNewLaw : ∀ n, let Z := ∫⁻ s, newVolume n s univ ∂(wp n : Measure (Ω n))
      Z ≠ 0 ∧ Z ≠ ⊤ ∧ (newLaw n : Measure X) =
        Z⁻¹ • (newVolume n ∘ₘ (wp n : Measure (Ω n))))
    (C : ℝ≥0∞) (hC : C ≠ ⊤)
    (hArea : ∀ n, (oldTotal n)⁻¹ *
      (∫⁻ s, newVolume n s univ ∂(wp n : Measure (Ω n))) ≤ C)
    (coefficient error : ℕ → ℝ≥0∞) (hCoefficient : ∀ τ, coefficient τ ≠ ⊤)
    (hError : Tendsto error atTop (𝓝 0))
    (hPointwise : ∀ τ, ∀ᶠ n in atTop, ∀ U : Set X, IsOpen U →
      ∀ᵐ s ∂(wp n : Measure (Ω n)), (oldTotal n)⁻¹ * oldVolume n s U ≤
        ((oldTotal n)⁻¹ * coefficient τ) * newVolume n s U + error τ) :
    (oldLimit : Measure X) ≪ (newLimit : Measure X) := by
  apply old_root_limit_absolutelyContinuous_of_root_domination newLaw oldLaw newLimit oldLimit
    hNew hOld (fun τ => coefficient τ * C) error (fun τ => ENNReal.mul_ne_top (hCoefficient τ) hC) hError
  intro τ
  filter_upwards [hPointwise τ] with n hn U hU
  let Z := ∫⁻ s, newVolume n s univ ∂(wp n : Measure (Ω n))
  obtain ⟨hZ,hZfin,hLaw⟩ := hNewLaw n
  have hNorm := original_root_barycenter_le_area_biased_barycenter (wp n) (oldVolume n) (newVolume n)
    (oldTotal n) (coefficient τ) (error τ) hU.measurableSet (hn U hU) hZ hZfin
  rw [← hOldLaw n,← hLaw] at hNorm
  apply hNorm.trans
  have hd : ((oldTotal n)⁻¹ * coefficient τ) * Z ≤ coefficient τ * C := calc
    _ = coefficient τ * ((oldTotal n)⁻¹ * Z) := by ac_rfl
    _ ≤ _ := by gcongr; exact hArea n
  gcongr

end WP.V5.Local.ConformalWitness.DenseEndpoint
