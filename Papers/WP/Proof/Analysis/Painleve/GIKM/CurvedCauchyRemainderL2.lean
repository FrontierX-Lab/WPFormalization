import Papers.WP.Proof.Analysis.Painleve.GIKM.CurvedCauchyKernel
import Papers.WP.Proof.Analysis.Painleve.GIKM.WeightedCauchySchur
import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-! The nonsingular diagonal remainder on the original bounded curve segment. -/

noncomputable section
set_option autoImplicit false

namespace WP.Analysis.PainleveCauchyActual

open Complex Filter MeasureTheory Set
open scoped ENNReal

/-- A bounded integral kernel on a finite measure space has the explicit L² bound. -/
theorem bounded_kernel_lintegral_square {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] {K : X × X → ℂ} {f : X → ℂ} {A : ℝ}
    (hK : Measurable K) (hf : Measurable f)
    (hRow : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, ‖K (x, y)‖ ≤ A)
    (hCol : ∀ᵐ y ∂μ, ∀ᵐ x ∂μ, ‖K (x, y)‖ ≤ A) :
    (∫⁻ x, ‖∫ y, K (x, y) * f y ∂μ‖ₑ ^ (2 : ℕ) ∂μ) ≤
      (ENNReal.ofReal A * μ univ) ^ (2 : ℕ) * ∫⁻ y, ‖f y‖ₑ ^ (2 : ℕ) ∂μ := by
  let H := fun z : X × X => ‖K z‖ₑ
  let C := ENNReal.ofReal A * μ univ
  let w := fun _ : X => (1 : ℝ≥0∞)
  have hRow' : ∀ᵐ x ∂μ, (∫⁻ y, H (x, y) * w y ∂μ) ≤ C * w x := by
    filter_upwards [hRow] with x hx
    simp only [w, mul_one, C, ← lintegral_const]
    apply lintegral_mono_ae
    filter_upwards [hx] with y hy
    exact (ofReal_norm (K (x, y))).symm.trans_le (ENNReal.ofReal_le_ofReal hy)
  have hCol' : ∀ᵐ y ∂μ, (∫⁻ x, w x * H (x, y) ∂μ) ≤ C * w y := by
    filter_upwards [hCol] with y hy
    simp only [w, one_mul, mul_one, C, ← lintegral_const]
    apply lintegral_mono_ae
    filter_upwards [hy] with x hx
    exact (ofReal_norm (K (x, y))).symm.trans_le (ENNReal.ofReal_le_ofReal hx)
  have hw₀ : ∀ᵐ x ∂μ, w x ≠ 0 := .of_forall fun _ => one_ne_zero
  have hw₁ : ∀ᵐ x ∂μ, w x ≠ ⊤ := .of_forall fun _ => ENNReal.one_ne_top
  have h := lintegral_square_schur μ μ hK.enorm measurable_const measurable_const
    hf.enorm hw₀ hw₁ hRow' hCol'
  calc
    _ ≤ ∫⁻ x, (∫⁻ y, H (x, y) * ‖f y‖ₑ ∂μ) ^ (2 : ℕ) ∂μ := by
      apply lintegral_mono
      intro x
      apply pow_le_pow_left' _ 2
      simpa only [H, enorm_mul] using enorm_integral_le_lintegral_enorm (fun y => K (x, y) * f y)
    _ ≤ _ := by simpa only [pow_two, C] using h

/-- The original curved-minus-straight Cauchy kernel in its fixed real parameter. -/
def curvedCauchyRemainder (γ δ : ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  δ p.2 / (γ p.2 - γ p.1) - ((p.2 : ℂ) - (p.1 : ℂ))⁻¹

/-- On the actual bounded segment, the diagonal remainder has the explicit
finite-measure L² bound. Its defining integral exists almost everywhere. -/
theorem curved_cauchy_remainder_integrable_and_square
    (γ δ : ℝ → ℂ) (a b m L : ℝ) (hm : 0 < m) (hL : 0 ≤ L)
    (hγ : Measurable γ) (hδ : Measurable δ)
    (hDerivative : ∀ t ∈ Icc a b, HasDerivAt γ (δ t) t)
    (hLipschitz : ∀ t ∈ Icc a b, ∀ s ∈ Icc a b, ‖δ t - δ s‖ ≤ L * |t - s|)
    (hChord : ∀ x ∈ Icc a b, ∀ s ∈ Icc a b, m * |s - x| ≤ ‖γ s - γ x‖)
    {f : ℝ → ℂ} (hf : Measurable f) (hf₂ : MemLp f 2 (volume.restrict (Icc a b))) :
    let μ := volume.restrict (Icc a b)
    let K := curvedCauchyRemainder γ δ
    (∀ᵐ x ∂μ, Integrable (fun s => K (x, s) * f s) μ) ∧
      (∫⁻ x, ‖∫ s, K (x, s) * f s ∂μ‖ₑ ^ (2 : ℕ) ∂μ) ≤
        (ENNReal.ofReal (L / m) * volume (Icc a b)) ^ (2 : ℕ) *
          ∫⁻ s, ‖f s‖ₑ ^ (2 : ℕ) ∂μ := by
  let μ : Measure ℝ := volume.restrict (Icc a b)
  let K := curvedCauchyRemainder γ δ
  have hK : Measurable K := by
    change Measurable (fun p : ℝ × ℝ =>
      δ p.2 / (γ p.2 - γ p.1) - ((p.2 : ℂ) - (p.1 : ℂ))⁻¹)
    fun_prop
  have hBound : ∀ x ∈ Icc a b, ∀ s ∈ Icc a b, ‖K (x, s)‖ ≤ L / m := by
    intro x hx s hs
    exact norm_curved_cauchy_sub_straight_le γ δ x s m L hm hL
      (fun t ht => hDerivative t (uIcc_subset_Icc hx hs ht))
      (fun t ht => hLipschitz t (uIcc_subset_Icc hx hs ht) s hs) (hChord x hx s hs)
  have hmem : ∀ᵐ t ∂μ, t ∈ Icc a b := ae_restrict_mem measurableSet_Icc
  have hF : Integrable f μ := hf₂.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  refine ⟨?_, ?_⟩
  · filter_upwards [hmem] with x hx
    have hMeas : Measurable (fun s => K (x, s) * f s) :=
      (hK.comp (measurable_const.prodMk measurable_id)).mul hf
    apply (hF.norm.const_mul (L / m)).mono' hMeas.aestronglyMeasurable
    filter_upwards [hmem] with s hs
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hBound x hx s hs) (norm_nonneg _)
  · have hRow : ∀ᵐ x ∂μ, ∀ᵐ s ∂μ, ‖K (x, s)‖ ≤ L / m :=
      hmem.mono fun x hx => hmem.mono (hBound x hx)
    have hCol : ∀ᵐ s ∂μ, ∀ᵐ x ∂μ, ‖K (x, s)‖ ≤ L / m :=
      hmem.mono fun s hs => hmem.mono fun x hx => hBound x hx s hs
    simpa only [μ, Measure.restrict_apply_univ] using
      bounded_kernel_lintegral_square μ hK hf hRow hCol

end WP.Analysis.PainleveCauchyActual
