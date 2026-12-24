import Papers.WP.Proof.Analysis.Painleve.GIKM.CurvedArcBilateralApproach

/-! Identification of the two displaced L² families with the actual curved integrals. -/

noncomputable section
set_option autoImplicit false

namespace WP.Analysis.PainleveCauchyActual

open Complex Filter MeasureTheory Set
open scoped ENNReal Topology SchwartzMap

variable {a b : ℝ}

def straightDisplacedKernel (x ε s : ℝ) : ℂ :=
  (cauchyFactor * ((s : ℂ) - ((x : ℂ) + (ε : ℂ) * I)))⁻¹

/-- The normalized Cauchy kernel on the actual displaced arc. -/
def curvedDisplacedKernel (γ δ : ℝ → ℂ) (x ε s : ℝ) : ℂ :=
  δ s * (cauchyFactor * (γ s - γ x - (ε : ℂ) * I * δ x))⁻¹

lemma norm_straightDisplacedKernel_le (x ε s : ℝ) (hε : ε ≠ 0) :
    ‖straightDisplacedKernel x ε s‖ ≤ ‖cauchyFactor‖⁻¹ * |ε|⁻¹ := by
  let z : ℂ := (s : ℂ) - ((x : ℂ) + (ε : ℂ) * I)
  have hImag : z.im = -ε := by simp [z, mul_im]
  have hDen : |ε| ≤ ‖z‖ := by
    have h := abs_im_le_norm z
    rwa [hImag, abs_neg] at h
  change ‖(cauchyFactor * z)⁻¹‖ ≤ _
  rw [mul_inv, norm_mul, norm_inv, norm_inv]
  exact mul_le_mul_of_nonneg_left (inv_anti₀ (abs_pos.mpr hε) hDen)
    (inv_nonneg.mpr (norm_nonneg _))

lemma curvedDisplacedKernel_split (γ δ : ℝ → ℂ) (x ε s : ℝ) :
    curvedDisplacedKernel γ δ x ε s =
      straightDisplacedKernel x ε s + cauchyFactor⁻¹ * curvedCauchyNormalRemainder γ δ x ε s := by
  unfold curvedDisplacedKernel straightDisplacedKernel curvedCauchyNormalRemainder
  have he : ((s : ℂ) - ((x : ℂ) + (ε : ℂ) * I)) =
      (((s - x : ℝ) : ℂ) - (ε : ℂ) * I) := by push_cast; ring
  rw [he, mul_inv, mul_inv, div_eq_mul_inv]
  ring

private lemma curvedDisplacedIntegral_split (arc : RegularCauchyArc a b)
    {x ε : ℝ} (hx : x ∈ Icc a b) (hε : ε ≠ 0)
    (hSlope : arc.chordConstant ≤ ‖arc.derivative x‖)
    (hShort : ∀ s ∈ Icc a b, 2 * arc.derivativeConstant * |s - x| ≤ arc.chordConstant)
    (f : 𝓢(ℝ, ℂ)) :
    (∫ s : ℝ in Icc a b, curvedDisplacedKernel arc.parameter arc.derivative x ε s * f s) =
      (∫ s : ℝ in Icc a b, f s * straightDisplacedKernel x ε s) +
        cauchyFactor⁻¹ * ∫ s : ℝ in Icc a b,
          curvedCauchyNormalRemainder arc.parameter arc.derivative x ε s * f s := by
  let μ : Measure ℝ := volume.restrict (Icc a b)
  let A := fun s : ℝ => f s * straightDisplacedKernel x ε s
  let B := fun s : ℝ => curvedCauchyNormalRemainder arc.parameter arc.derivative x ε s * f s
  have hA : Integrable A μ := by
    have hm : Measurable A := by
      unfold A straightDisplacedKernel
      fun_prop
    apply (f.integrable.norm.const_mul (‖cauchyFactor‖⁻¹ * |ε|⁻¹)).restrict.mono'
      hm.aestronglyMeasurable
    apply Eventually.of_forall
    intro s
    change ‖f s * straightDisplacedKernel x ε s‖ ≤ _
    rw [norm_mul, mul_comm ‖f s‖]
    exact mul_le_mul_of_nonneg_right (norm_straightDisplacedKernel_le x ε s hε) (norm_nonneg _)
  have hB : Integrable B μ := by
    have hm : Measurable B := by
      have hγ := arc.measurable_parameter
      have hδ := arc.measurable_derivative
      unfold B curvedCauchyNormalRemainder
      fun_prop
    have hfInt : Integrable f (volume : Measure ℝ) := f.integrable
    have hBound := (hfInt.norm.const_mul
      (4 * arc.derivativeConstant / arc.chordConstant)).restrict (s := Icc a b)
    apply hBound.mono' hm.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with s hs
    change ‖curvedCauchyNormalRemainder arc.parameter arc.derivative x ε s * f s‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right
      (norm_curved_cauchy_normal_sub_straight_le arc.parameter arc.derivative x s ε
        arc.chordConstant arc.derivativeConstant hε arc.chord_pos arc.derivative_nonneg
        hSlope (hShort s hs)
        (fun t ht => arc.hasDerivAt t (uIcc_subset_Icc hx hs ht))
        (fun t ht => arc.derivative_lipschitz t (uIcc_subset_Icc hx hs ht) x hx)) (norm_nonneg _)
  change (∫ s, curvedDisplacedKernel arc.parameter arc.derivative x ε s * f s ∂μ) =
    (∫ s, A s ∂μ) + cauchyFactor⁻¹ * ∫ s, B s ∂μ
  rw [← integral_const_mul, ← integral_add hA (hB.const_mul _)]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro s
  change curvedDisplacedKernel arc.parameter arc.derivative x ε s * f s = A s + cauchyFactor⁻¹ * B s
  rw [curvedDisplacedKernel_split]
  dsimp only [A, B]
  ring

private lemma supportedCurvedDisplacedIntegral_ae (arc : RegularCauchyArc a b)
    (hSlope : ∀ x ∈ Icc a b, arc.chordConstant ≤ ‖arc.derivative x‖)
    (hShort : ∀ x ∈ Icc a b, ∀ s ∈ Icc a b,
      2 * arc.derivativeConstant * |s - x| ≤ arc.chordConstant)
    (f : 𝓢(ℝ, ℂ)) (hf : ∀ x ∉ Icc a b, f x = 0) {ε : ℝ} (hε : ε ≠ 0)
    (L : Lp ℂ 2 (volume : Measure ℝ))
    (hL : (L : ℝ → ℂ) =ᵐ[volume] fun x : ℝ => ∫ s : ℝ, f s * straightDisplacedKernel x ε s) :
    ((restrictLine (Icc a b) L +
        cauchyFactor⁻¹ • normalRemainderL2 arc hSlope hShort (schwartzArcDensity f) ε :
      RestrictedLineL2 (Icc a b)) : ℝ → ℂ) =ᵐ[volume.restrict (Icc a b)]
      fun x : ℝ =>
        ∫ s : ℝ in Icc a b, curvedDisplacedKernel arc.parameter arc.derivative x ε s * f s := by
  let μ : Measure ℝ := volume.restrict (Icc a b)
  let D := normalRemainderL2 arc hSlope hShort (schwartzArcDensity f) ε
  have hLine := (restrictLine_ae (Icc a b) L).trans (ae_mono Measure.restrict_le_self hL)
  have hR : (D : ℝ → ℂ) =ᵐ[μ] fun x : ℝ => ∫ s : ℝ in Icc a b,
        curvedCauchyNormalRemainder arc.parameter arc.derivative x ε s * f s := by
    filter_upwards [normalRemainderL2_ae arc hSlope hShort (schwartzArcDensity f) ε] with x hx
    rw [hx]
    exact integral_congr_ae ((schwartzArcDensity_ae f).mono fun s hs => congrArg (_ * ·) hs)
  filter_upwards [hLine, hR, Lp.coeFn_add (restrictLine (Icc a b) L) (cauchyFactor⁻¹ • D),
    Lp.coeFn_smul cauchyFactor⁻¹ D,
    ae_restrict_mem (μ := volume) measurableSet_Icc] with x h₁ h₂ h₃ h₄ hx
  rw [h₃, Pi.add_apply, h₁, h₄, Pi.smul_apply, smul_eq_mul, h₂,
    curvedDisplacedIntegral_split arc hx hε (hSlope x hx) (hShort x hx) f]
  congr 1
  rw [← integral_indicator measurableSet_Icc]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro s
  by_cases hs : s ∈ Icc a b
  · rw [indicator_of_mem hs]
  · rw [indicator_of_notMem hs]
    change f s * straightDisplacedKernel x ε s = 0
    rw [hf s hs, zero_mul]

/-- The upper L² family is represented by integration at the actual point
reached by a positive displacement along the original curve normal. -/
theorem supportedUpperCurvedArcAtHeight_ae (arc : RegularCauchyArc a b)
    (hSlope : ∀ x ∈ Icc a b, arc.chordConstant ≤ ‖arc.derivative x‖)
    (hShort : ∀ x ∈ Icc a b, ∀ s ∈ Icc a b,
      2 * arc.derivativeConstant * |s - x| ≤ arc.chordConstant)
    (f : 𝓢(ℝ, ℂ)) (hf : ∀ x ∉ Icc a b, f x = 0) {y : ℝ} (hy : 0 < y) :
    (supportedUpperCurvedArcAtHeight arc hSlope hShort f y : ℝ → ℂ) =ᵐ[volume.restrict (Icc a b)]
      fun x : ℝ =>
        ∫ s : ℝ in Icc a b, curvedDisplacedKernel arc.parameter arc.derivative x y s * f s := by
  unfold supportedUpperCurvedArcAtHeight
  have hLine : (upperCauchyAtHeight y (f.toLp 2 volume) : ℝ → ℂ) =ᵐ[volume]
      fun x : ℝ => ∫ s : ℝ, f s * straightDisplacedKernel x y s :=
    upperCauchyAtHeight_ae_eq_integral f hy
  exact supportedCurvedDisplacedIntegral_ae arc hSlope hShort f hf (ε := y) hy.ne'
    (upperCauchyAtHeight y (f.toLp 2 volume)) hLine

/-- The lower L² family is represented by integration at the actual point
reached by a negative displacement along the original curve normal. -/
theorem supportedLowerCurvedArcAtDepth_ae (arc : RegularCauchyArc a b)
    (hSlope : ∀ x ∈ Icc a b, arc.chordConstant ≤ ‖arc.derivative x‖)
    (hShort : ∀ x ∈ Icc a b, ∀ s ∈ Icc a b,
      2 * arc.derivativeConstant * |s - x| ≤ arc.chordConstant)
    (f : 𝓢(ℝ, ℂ)) (hf : ∀ x ∉ Icc a b, f x = 0) {y : ℝ} (hy : 0 < y) :
    (supportedLowerCurvedArcAtDepth arc hSlope hShort f y : ℝ → ℂ) =ᵐ[volume.restrict (Icc a b)]
      fun x : ℝ =>
        ∫ s : ℝ in Icc a b, curvedDisplacedKernel arc.parameter arc.derivative x (-y) s * f s := by
  unfold supportedLowerCurvedArcAtDepth
  have hLine : (lowerCauchyAtDepth y (f.toLp 2 volume) : ℝ → ℂ) =ᵐ[volume]
      fun x : ℝ => ∫ s : ℝ, f s * straightDisplacedKernel x (-y) s := by
    simpa only [straightDisplacedKernel, ofReal_neg, neg_mul, ← sub_eq_add_neg] using
      lowerCauchyAtDepth_ae_eq_integral f hy
  exact supportedCurvedDisplacedIntegral_ae arc hSlope hShort f hf (ε := -y)
    (neg_ne_zero.mpr hy.ne') (lowerCauchyAtDepth y (f.toLp 2 volume)) hLine

end WP.Analysis.PainleveCauchyActual
