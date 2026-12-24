import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualSaddleContourGlobalNormalL2
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualCurvedArcCauchyAtOffset

/-! Literal bilateral normal traces on the entire original saddle contour. -/

noncomputable section
set_option autoImplicit false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex Filter MeasureTheory Set PainleveCauchyActual
open scoped ENNReal Topology SchwartzMap

local notation "RealLineL2" => Lp ℂ 2 (volume : Measure ℝ)

private lemma normalized_saddleNormalRemainderL2_zero {a : ℝ} (ha : 0 < a) (f : RealLineL2) :
    cauchyFactor⁻¹ • saddleNormalRemainderL2 ha f 0 = saddleCauchyRemainderL2 ha f := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_smul cauchyFactor⁻¹ (saddleNormalRemainderL2 ha f 0),
    saddleNormalRemainderL2_ae ha f (ε := 0) (by norm_num), saddleCauchyRemainderL2_ae ha f]
    with x h₁ h₂ h₃
  rw [h₁, Pi.smul_apply, smul_eq_mul, h₂, h₃]
  simp only [curvedCauchyNormalRemainder_zero]

/-- Positive normal approach in the original whole-line parameter. -/
def upperSaddleCauchyAtHeight {a : ℝ} (ha : 0 < a) (f : RealLineL2) (y : ℝ) : RealLineL2 :=
  upperCauchyAtHeight y f + cauchyFactor⁻¹ • saddleNormalRemainderL2 ha f y

/-- Negative normal approach in the original whole-line parameter. -/
def lowerSaddleCauchyAtDepth {a : ℝ} (ha : 0 < a) (f : RealLineL2) (y : ℝ) : RealLineL2 :=
  lowerCauchyAtDepth y f + cauchyFactor⁻¹ • saddleNormalRemainderL2 ha f (-y)

/-- The actual global upper family converges strongly to its curved boundary. -/
theorem tendsto_upperSaddleCauchyAtHeight {a : ℝ} (ha : 0 < a) (f : RealLineL2) :
    Tendsto (upperSaddleCauchyAtHeight ha f) (𝓝[>] (0 : ℝ))
      (𝓝 (upperSaddleCauchyBoundary ha f)) := by
  have hLine := (upperCauchyAtHeight_tendsto f).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have hSide : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] (0 : ℝ) := nhdsWithin_mono _ (fun _ hx => ne_of_gt hx)
  have hRest := ((tendsto_saddleNormalRemainderL2 ha f).mono_left hSide).const_smul (cauchyFactor⁻¹)
  have h := hLine.add hRest
  rw [normalized_saddleNormalRemainderL2_zero ha f] at h
  exact h

/-- The actual global lower family converges strongly to its curved boundary. -/
theorem tendsto_lowerSaddleCauchyAtDepth {a : ℝ} (ha : 0 < a) (f : RealLineL2) :
    Tendsto (lowerSaddleCauchyAtDepth ha f) (𝓝[>] (0 : ℝ))
      (𝓝 (lowerSaddleCauchyBoundary ha f)) := by
  have hCont : ContinuousWithinAt (fun y : ℝ => -y) (Ioi 0) 0 :=
    continuous_neg.continuousAt.continuousWithinAt
  have hMaps : MapsTo (fun y : ℝ => -y) (Ioi 0) ({0} : Set ℝ)ᶜ :=
    fun y hy => neg_ne_zero.mpr (ne_of_gt hy)
  have hSide : Tendsto (fun y : ℝ => -y) (𝓝[>] (0 : ℝ)) (𝓝[≠] (0 : ℝ)) := by
    simpa only [neg_zero] using hCont.tendsto_nhdsWithin hMaps
  have hRest := ((tendsto_saddleNormalRemainderL2 ha f).comp hSide).const_smul (cauchyFactor⁻¹)
  have hLine := (lowerCauchyAtDepth_tendsto f).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have h := hLine.add hRest
  rw [normalized_saddleNormalRemainderL2_zero ha f] at h
  exact h

private lemma saddleDisplacedIntegral_split {a : ℝ} (ha : 0 < a) (x : ℝ) {ε : ℝ}
    (hε : ε ≠ 0) (hSmall : |ε| ≤ 1 / 2000000)
    (f : ℝ → ℂ) (hf : Integrable f) (hmf : Measurable f) :
    (∫ s : ℝ, curvedDisplacedKernel (saddleContour a) (saddleContourDeriv a) x ε s * f s) =
      (∫ s : ℝ, f s * straightDisplacedKernel x ε s) +
        cauchyFactor⁻¹ * ∫ s : ℝ,
          curvedCauchyNormalRemainder (saddleContour a) (saddleContourDeriv a) x ε s * f s := by
  let A := fun s : ℝ => f s * straightDisplacedKernel x ε s
  let B := fun s : ℝ =>
    curvedCauchyNormalRemainder (saddleContour a) (saddleContourDeriv a) x ε s * f s
  have hA : Integrable A volume := by
    have hm : Measurable A := by unfold A straightDisplacedKernel; fun_prop
    apply (hf.norm.const_mul (‖cauchyFactor‖⁻¹ * |ε|⁻¹)).mono' hm.aestronglyMeasurable
    exact .of_forall fun s => by
      change ‖f s * straightDisplacedKernel x ε s‖ ≤ _
      rw [norm_mul, mul_comm ‖f s‖]
      exact mul_le_mul_of_nonneg_right (norm_straightDisplacedKernel_le x ε s hε) (norm_nonneg _)
  have hB : Integrable B volume := by
    have hm : Measurable B := by
      have hC := (saddleContour_continuous a).measurable
      have hD := (continuous_saddleContourDeriv a).measurable
      unfold B curvedCauchyNormalRemainder
      fun_prop
    apply (hf.norm.const_mul 4000).mono' hm.aestronglyMeasurable
    exact .of_forall fun s => by
      change ‖curvedCauchyNormalRemainder (saddleContour a) (saddleContourDeriv a) x ε s * f s‖ ≤ _
      rw [norm_mul]
      have h := norm_saddleContour_cauchy_normal_remainder_le ha hε hSmall x s
      have hScale : (4000 : ℝ) / (1 + |x| + |s|) ≤ 4000 :=
        div_le_self (by norm_num) (by linarith [abs_nonneg x, abs_nonneg s])
      exact mul_le_mul_of_nonneg_right (h.trans hScale) (norm_nonneg _)
  change _ = (∫ s, A s) + cauchyFactor⁻¹ * ∫ s, B s
  rw [← integral_const_mul, ← integral_add hA (hB.const_mul _)]
  apply integral_congr_ae
  exact .of_forall fun s => by
    change curvedDisplacedKernel (saddleContour a) (saddleContourDeriv a) x ε s * f s =
      A s + cauchyFactor⁻¹ * B s
    rw [curvedDisplacedKernel_split]
    dsimp only [A, B]
    ring

private lemma saddleDisplacedIntegral_ae {a : ℝ} (ha : 0 < a) {ε : ℝ} (hε : ε ≠ 0)
    (hSmall : |ε| ≤ 1 / 2000000) (f : 𝓢(ℝ, ℂ)) (L : RealLineL2)
    (hL : (L : ℝ → ℂ) =ᵐ[volume] fun x => ∫ s : ℝ, f s * straightDisplacedKernel x ε s) :
    ((L + cauchyFactor⁻¹ • saddleNormalRemainderL2 ha (f.toLp 2 volume) ε : RealLineL2) : ℝ → ℂ)
      =ᵐ[volume] fun x =>
        ∫ s : ℝ, curvedDisplacedKernel (saddleContour a) (saddleContourDeriv a) x ε s * f s := by
  let D := saddleNormalRemainderL2 ha (f.toLp 2 volume) ε
  have hR : (D : ℝ → ℂ) =ᵐ[volume] fun x => ∫ s : ℝ,
      curvedCauchyNormalRemainder (saddleContour a) (saddleContourDeriv a) x ε s * f s := by
    filter_upwards [saddleNormalRemainderL2_ae ha (f.toLp 2 volume) hSmall] with x hx
    rw [hx]
    exact integral_congr_ae ((f.coeFn_toLp 2 volume).mono fun s hs => congrArg (_ * ·) hs)
  filter_upwards [hL, hR, Lp.coeFn_add L (cauchyFactor⁻¹ • D), Lp.coeFn_smul cauchyFactor⁻¹ D]
    with x h₁ h₂ h₃ h₄
  rw [h₃, Pi.add_apply, h₁, h₄, Pi.smul_apply, smul_eq_mul, h₂,
    saddleDisplacedIntegral_split ha x hε hSmall f f.integrable f.continuous.measurable]

/-- Positive small normal displacement agrees with the literal full-contour integral. -/
theorem upperSaddleCauchyAtHeight_ae {a : ℝ} (ha : 0 < a) (f : 𝓢(ℝ, ℂ)) {y : ℝ}
    (hy : 0 < y) (hSmall : y ≤ 1 / 2000000) :
    (upperSaddleCauchyAtHeight ha (f.toLp 2 volume) y : ℝ → ℂ) =ᵐ[volume]
      fun x => ∫ s : ℝ,
        curvedDisplacedKernel (saddleContour a) (saddleContourDeriv a) x y s * f s :=
  saddleDisplacedIntegral_ae ha hy.ne' (by simpa [abs_of_pos hy] using hSmall) f _
    (upperCauchyAtHeight_ae_eq_integral f hy)

/-- Negative small normal displacement agrees with the literal full-contour integral. -/
theorem lowerSaddleCauchyAtDepth_ae {a : ℝ} (ha : 0 < a) (f : 𝓢(ℝ, ℂ)) {y : ℝ}
    (hy : 0 < y) (hSmall : y ≤ 1 / 2000000) :
    (lowerSaddleCauchyAtDepth ha (f.toLp 2 volume) y : ℝ → ℂ) =ᵐ[volume]
      fun x => ∫ s : ℝ,
        curvedDisplacedKernel (saddleContour a) (saddleContourDeriv a) x (-y) s * f s := by
  have hDepth : |(-y)| ≤ 1 / 2000000 := by simpa [abs_of_pos hy] using hSmall
  apply saddleDisplacedIntegral_ae ha (neg_ne_zero.mpr hy.ne') hDepth f
  simpa only [straightDisplacedKernel, ofReal_neg, neg_mul, ← sub_eq_add_neg] using
    lowerCauchyAtDepth_ae_eq_integral f hy

private lemma saddleDisplacedIntegral_ae_of_integrable {a : ℝ} (ha : 0 < a) {ε : ℝ} (hε : ε ≠ 0)
    (hSmall : |ε| ≤ 1 / 2000000) (f : RealLineL2) (hf : Integrable (f : ℝ → ℂ))
    (L : RealLineL2)
    (hL : (L : ℝ → ℂ) =ᵐ[volume] fun x => ∫ s : ℝ, f s * straightDisplacedKernel x ε s) :
    ((L + cauchyFactor⁻¹ • saddleNormalRemainderL2 ha f ε : RealLineL2) : ℝ → ℂ)
      =ᵐ[volume] fun x =>
        ∫ s : ℝ, curvedDisplacedKernel (saddleContour a) (saddleContourDeriv a) x ε s * f s := by
  let D := saddleNormalRemainderL2 ha f ε
  filter_upwards [hL, saddleNormalRemainderL2_ae ha f hSmall,
    Lp.coeFn_add L (cauchyFactor⁻¹ • D), Lp.coeFn_smul cauchyFactor⁻¹ D]
    with x h₁ h₂ h₃ h₄
  rw [h₃, Pi.add_apply, h₁, h₄, Pi.smul_apply, smul_eq_mul, h₂,
    saddleDisplacedIntegral_split ha x hε hSmall f hf (Lp.stronglyMeasurable f).measurable]

/-- The exact positive displaced integral for arbitrary integrable L² densities. -/
theorem upperSaddleCauchyAtHeight_ae_of_integrable {a : ℝ} (ha : 0 < a) (f : RealLineL2)
    (hf : Integrable (f : ℝ → ℂ)) {y : ℝ} (hy : 0 < y) (hSmall : y ≤ 1 / 2000000) :
    (upperSaddleCauchyAtHeight ha f y : ℝ → ℂ) =ᵐ[volume]
      fun x => ∫ s : ℝ,
        curvedDisplacedKernel (saddleContour a) (saddleContourDeriv a) x y s * f s :=
  saddleDisplacedIntegral_ae_of_integrable ha hy.ne' (by simpa [abs_of_pos hy] using hSmall) f hf _
    (upperCauchyAtHeight_ae_eq_integral_of_integrable f hf hy)

/-- The exact negative displaced integral for arbitrary integrable L² densities. -/
theorem lowerSaddleCauchyAtDepth_ae_of_integrable {a : ℝ} (ha : 0 < a) (f : RealLineL2)
    (hf : Integrable (f : ℝ → ℂ)) {y : ℝ} (hy : 0 < y) (hSmall : y ≤ 1 / 2000000) :
    (lowerSaddleCauchyAtDepth ha f y : ℝ → ℂ) =ᵐ[volume]
      fun x => ∫ s : ℝ,
        curvedDisplacedKernel (saddleContour a) (saddleContourDeriv a) x (-y) s * f s := by
  have hDepth : |(-y)| ≤ 1 / 2000000 := by simpa [abs_of_pos hy] using hSmall
  apply saddleDisplacedIntegral_ae_of_integrable ha (neg_ne_zero.mpr hy.ne') hDepth f hf
  simpa only [straightDisplacedKernel, ofReal_neg, neg_mul, ← sub_eq_add_neg] using
    lowerCauchyAtDepth_ae_eq_integral_of_integrable f hf hy

end WP.Analysis.PainleveKapaevSaddleActual
