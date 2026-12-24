import Papers.WP.Proof.Analysis.Painleve.GIKM.CurvedCauchyJunction
import Papers.WP.Proof.Analysis.Painleve.GIKM.WeightedCauchySchur

/-! The original cross-arm Cauchy kernel on two bounded curved junction arms. -/

noncomputable section
set_option autoImplicit false

namespace WP.Analysis.PainleveCauchyActual

open Complex Filter MeasureTheory Set
open scoped ENNReal

def inverseRootWeight (t : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.sqrt t)⁻¹

private lemma measurable_inverseRootWeight : Measurable inverseRootWeight := by
  unfold inverseRootWeight
  fun_prop

lemma lintegral_inverse_sum_weight {s : ℝ} (hs : 0 < s) :
    (∫⁻ t : ℝ in Ioi 0, ENNReal.ofReal ((Real.sqrt t)⁻¹ / (s + t))) =
      ENNReal.ofReal Real.pi * inverseRootWeight s := by
  have hInt : IntegrableOn (fun t : ℝ => (Real.sqrt t)⁻¹ / (s + t)) (Ioi 0) := by
    by_contra! h
    have he := integral_halfLine_cauchy_weight hs
    change (∫ t in Ioi (0 : ℝ), (Real.sqrt t)⁻¹ / (s + t)) = _ at he
    rw [integral_undef h] at he
    exact ((div_pos Real.pi_pos (Real.sqrt_pos.mpr hs)).ne' he.symm)
  have hNN : ∀ᵐ t ∂volume.restrict (Ioi 0), 0 ≤ (Real.sqrt t)⁻¹ / (s + t) := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    exact div_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (add_nonneg hs.le (le_of_lt ht))
  rw [← ofReal_integral_eq_lintegral_ofReal hInt hNN]
  rw [integral_halfLine_cauchy_weight hs, div_eq_mul_inv, ENNReal.ofReal_mul Real.pi_pos.le]
  rfl

private lemma restricted_inverse_sum_weight_le {s A : ℝ} {T : Set ℝ}
    (hT : T ⊆ Ioi 0) (hs : 0 < s) (hA : 0 ≤ A) :
    (∫⁻ t : ℝ in T, ENNReal.ofReal (A / (s + t)) * inverseRootWeight t) ≤
      ENNReal.ofReal (A * Real.pi) * inverseRootWeight s := by
  have hm : Measurable (fun t : ℝ => ENNReal.ofReal ((Real.sqrt t)⁻¹ / (s + t))) := by
    fun_prop
  calc
    _ ≤ ∫⁻ t : ℝ in Ioi 0, ENNReal.ofReal (A / (s + t)) * inverseRootWeight t :=
      lintegral_mono_set hT
    _ = ENNReal.ofReal A * (∫⁻ t : ℝ in Ioi 0, ENNReal.ofReal ((Real.sqrt t)⁻¹ / (s + t))) := by
      rw [← lintegral_const_mul _ hm]
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
      have hPos : 0 < s + t := add_pos hs ht
      rw [inverseRootWeight, ← ENNReal.ofReal_mul (div_nonneg hA hPos.le), ← ENNReal.ofReal_mul hA]
      congr 1
      ring
    _ = _ := by
      rw [lintegral_inverse_sum_weight hs, ENNReal.ofReal_mul hA, mul_assoc]

/-- An inverse-sum bound gives the same L² bound on measurable subsets of the positive
half-line, including the entire half-line. -/
theorem inverse_sum_kernel_lintegral_square_on {S T : Set ℝ} {A : ℝ}
    (hS : MeasurableSet S) (hT : MeasurableSet T)
    (hSpos : S ⊆ Ioi 0) (hTpos : T ⊆ Ioi 0) (hA : 0 ≤ A)
    {K : ℝ × ℝ → ℂ} {f : ℝ → ℂ} (hK : Measurable K) (hf : Measurable f)
    (hB : ∀ s ∈ S, ∀ t ∈ T, ‖K (s, t)‖ ≤ A / (s + t)) :
    (∫⁻ s : ℝ in S, ‖∫ t : ℝ in T, K (s, t) * f t‖ₑ ^ (2 : ℕ)) ≤
      ENNReal.ofReal (A * Real.pi) ^ (2 : ℕ) * ∫⁻ t : ℝ in T, ‖f t‖ₑ ^ (2 : ℕ) := by
  let μ := (volume : Measure ℝ).restrict (S)
  let ν := (volume : Measure ℝ).restrict (T)
  let H := fun p : ℝ × ℝ => ‖K p‖ₑ
  let C := ENNReal.ofReal (A * Real.pi)
  have hμ : ∀ᵐ s ∂μ, s ∈ S := ae_restrict_mem hS
  have hν : ∀ᵐ t ∂ν, t ∈ T := ae_restrict_mem hT
  have h₀ : ∀ᵐ t ∂ν, inverseRootWeight t ≠ 0 :=
    hν.mono fun _ ht => (ENNReal.ofReal_pos.mpr (inv_pos.mpr (Real.sqrt_pos.mpr (hTpos ht)))).ne'
  have h₁ : ∀ᵐ t ∂ν, inverseRootWeight t ≠ ⊤ := .of_forall fun _ => ENNReal.ofReal_ne_top
  have hRow : ∀ᵐ s ∂μ, (∫⁻ t, H (s, t) * inverseRootWeight t ∂ν) ≤
      C * inverseRootWeight s := by
    filter_upwards [hμ] with s hs
    apply le_trans (b := ∫⁻ t, ENNReal.ofReal (A / (s + t)) * inverseRootWeight t ∂ν)
    · apply lintegral_mono_ae
      filter_upwards [hν] with t ht
      have hk : H (s, t) ≤ ENNReal.ofReal (A / (s + t)) :=
        (ofReal_norm (K (s, t))).symm.trans_le (ENNReal.ofReal_le_ofReal (hB s hs t ht))
      exact mul_le_mul_left hk (inverseRootWeight t)
    · exact restricted_inverse_sum_weight_le hTpos (hSpos hs) hA
  have hCol : ∀ᵐ t ∂ν, (∫⁻ s, inverseRootWeight s * H (s, t) ∂μ) ≤
      C * inverseRootWeight t := by
    filter_upwards [hν] with t ht
    apply le_trans (b := ∫⁻ s, ENNReal.ofReal (A / (t + s)) * inverseRootWeight s ∂μ)
    · apply lintegral_mono_ae
      filter_upwards [hμ] with s hs
      rw [mul_comm (inverseRootWeight s), add_comm t s]
      have hk : H (s, t) ≤ ENNReal.ofReal (A / (s + t)) :=
        (ofReal_norm (K (s, t))).symm.trans_le (ENNReal.ofReal_le_ofReal (hB s hs t ht))
      exact mul_le_mul_left hk (inverseRootWeight s)
    · exact restricted_inverse_sum_weight_le hSpos (hTpos ht) hA
  have hSchur := lintegral_square_schur μ ν hK.enorm measurable_inverseRootWeight
    measurable_inverseRootWeight hf.enorm h₀ h₁ hRow hCol
  calc
    _ ≤ ∫⁻ s, (∫⁻ t, H (s, t) * ‖f t‖ₑ ∂ν) ^ (2 : ℕ) ∂μ := by
      apply lintegral_mono
      intro s
      apply pow_le_pow_left' _ 2
      simpa only [H, enorm_mul] using
        enorm_integral_le_lintegral_enorm (μ := ν) (fun t => K (s, t) * f t)
    _ ≤ _ := by simpa only [pow_two, C, μ, ν] using hSchur

/-- An inverse-sum bound on a complex kernel gives the same angular L² bound
uniformly in the two original truncation radii. -/
theorem inverse_sum_kernel_lintegral_square {a b A : ℝ} (hA : 0 ≤ A)
    {K : ℝ × ℝ → ℂ} {f : ℝ → ℂ} (hK : Measurable K) (hf : Measurable f)
    (hB : ∀ s ∈ Ioc 0 a, ∀ t ∈ Ioc 0 b, ‖K (s, t)‖ ≤ A / (s + t)) :
    (∫⁻ s : ℝ in Ioc 0 a, ‖∫ t : ℝ in Ioc 0 b, K (s, t) * f t‖ₑ ^ (2 : ℕ)) ≤
      ENNReal.ofReal (A * Real.pi) ^ (2 : ℕ) * ∫⁻ t : ℝ in Ioc 0 b, ‖f t‖ₑ ^ (2 : ℕ) :=
  inverse_sum_kernel_lintegral_square_on measurableSet_Ioc measurableSet_Ioc
    (fun _ hs => hs.1) (fun _ ht => ht.1) hA hK hf hB

set_option maxHeartbeats 600000 in
-- Elaborating the two restricted integrals and the explicit curved kernel needs the larger budget.
/-- The actual Cauchy kernel from one curved arm to a transverse curved arm
has a radius-independent L² bound depending on the original tangent angle. -/
theorem curved_cross_arm_cauchy_lintegral_square {v w z₀ : ℂ} {a b D : ℝ}
    (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (hvw : v ≠ w) (hD : 0 ≤ D)
    {γ η δ : ℝ → ℂ} (hγ : Measurable γ) (hη : Measurable η) (hδ : Measurable δ)
    (hγTangent : ∀ s ∈ Ioc 0 a, ‖γ s - z₀ - (s : ℂ) * v‖ ≤ (‖v - w‖ / 4) * s)
    (hηTangent : ∀ t ∈ Ioc 0 b, ‖η t - z₀ - (t : ℂ) * w‖ ≤ (‖v - w‖ / 4) * t)
    (hδNorm : ∀ t ∈ Ioc 0 b, ‖δ t‖ ≤ D) {f : ℝ → ℂ} (hf : Measurable f) :
    (∫⁻ s : ℝ in Ioc 0 a, ‖∫ t : ℝ in Ioc 0 b, (δ t / (η t - γ s)) * f t‖ₑ ^ (2 : ℕ)) ≤
      ENNReal.ofReal ((4 * D / ‖v - w‖) * Real.pi) ^ (2 : ℕ) *
        ∫⁻ t : ℝ in Ioc 0 b, ‖f t‖ₑ ^ (2 : ℕ) := by
  let K := fun p : ℝ × ℝ => δ p.2 / (η p.2 - γ p.1)
  have hK : Measurable K :=
    (hδ.comp measurable_snd).div ((hη.comp measurable_snd).sub (hγ.comp measurable_fst))
  have hA : 0 ≤ 4 * D / ‖v - w‖ :=
    div_nonneg (mul_nonneg (by norm_num) hD) (norm_nonneg _)
  have hB : ∀ s ∈ Ioc 0 a, ∀ t ∈ Ioc 0 b,
      ‖K (s, t)‖ ≤ (4 * D / ‖v - w‖) / (s + t) := by
    intro s hs t ht
    exact norm_curved_junction_cauchy_kernel_le (z₀ := z₀) (z₁ := γ s) (z₂ := η t) (d := δ t)
      (s := s) (t := t) (D := D) hv hw hvw hs.1 ht.1.le
      (hγTangent s hs) (hηTangent t ht) (hδNorm t ht)
  exact inverse_sum_kernel_lintegral_square (a := a) (b := b) (K := K) (f := f) hA hK hf hB

end WP.Analysis.PainleveCauchyActual
