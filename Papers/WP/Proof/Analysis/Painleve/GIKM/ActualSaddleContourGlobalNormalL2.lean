import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualSaddleContourBoundaryOperators
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualSaddleContourGlobalNormalBound
import Papers.WP.Proof.Analysis.Painleve.GIKM.CurvedCauchyNormalL2

/-! Strong L² convergence on the whole original saddle contour. -/

noncomputable section
set_option autoImplicit false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex Filter MeasureTheory Set PainleveCauchyActual
open scoped ENNReal Topology

local notation "RealLineL2" => Lp ℂ 2 (volume : Measure ℝ)

private def admissibleDisplacement (ε : ℝ) : ℝ :=
  if |ε| ≤ 1 / 2000000 then ε else 0

private lemma admissibleDisplacement_abs_le (ε : ℝ) :
    |admissibleDisplacement ε| ≤ 1 / 2000000 := by
  unfold admissibleDisplacement
  split_ifs with h
  · exact h
  · norm_num

private lemma admissibleDisplacement_eventually_eq :
    admissibleDisplacement =ᶠ[𝓝[≠] (0 : ℝ)] id := by
  have h := (continuous_abs.continuousAt (x := (0 : ℝ))).eventually_le_const
    (show |(0 : ℝ)| < 1 / 2000000 by norm_num)
  filter_upwards [h.filter_mono nhdsWithin_le_nhds] with ε hε
  change (if |ε| ≤ 1 / 2000000 then ε else 0) = ε
  exact ite_eq_left hε

private def normalMajorant (x s : ℝ) : ℝ := 4000 / (1 + |x| + |s|)

private lemma normalMajorant_nonneg (x s : ℝ) : 0 ≤ normalMajorant x s := by
  unfold normalMajorant
  positivity

private lemma normalMajorant_integrable_and_memLp (f : RealLineL2) :
    (∀ᵐ x ∂volume, Integrable (fun s => normalMajorant x s * ‖f s‖) volume) ∧
    MemLp (fun x => ∫ s, normalMajorant x s * ‖f s‖) 2 volume := by
  let K := fun p : ℝ × ℝ => (normalMajorant p.1 p.2 : ℂ)
  let F := fun s : ℝ => (‖f s‖ : ℂ)
  have hMeas := (Lp.stronglyMeasurable f).measurable
  have hK : Measurable K := by unfold K normalMajorant; fun_prop
  have hF : Measurable F := by dsimp [F]; fun_prop
  have hF₂ : MemLp F 2 volume := (Lp.memLp f).of_le hF.aestronglyMeasurable
    (.of_forall fun s => by simp [F])
  have hBound (x s : ℝ) : ‖K (x, s)‖ ≤ 4000 / (1 + |x| + |s|) := by
    change ‖(normalMajorant x s : ℂ)‖ ≤ normalMajorant x s
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (normalMajorant_nonneg x s)]
  obtain ⟨hInt, hLp, _⟩ := inverse_combined_radius_kernel_memLp hK hF hF₂ (by norm_num) hBound
  have hReal : ∀ᵐ x ∂volume, Integrable (fun s => normalMajorant x s * ‖f s‖) volume := by
    filter_upwards [hInt] with x hx
    simpa [K, F, Complex.mul_re] using hx.re
  refine ⟨hReal, hLp.re.ae_eq ?_⟩
  filter_upwards [hInt] with x hx
  rw [← integral_re hx]
  simp [K, F]

private lemma norm_saddleNormalKernel_le {a : ℝ} (ha : 0 < a) (ε x s : ℝ) :
    ‖curvedCauchyNormalRemainder (saddleContour a) (saddleContourDeriv a)
      x (admissibleDisplacement ε) s‖ ≤ normalMajorant x s := by
  by_cases hε : admissibleDisplacement ε = 0
  · rw [hε, curvedCauchyNormalRemainder_zero]
    refine (norm_saddleContour_cauchy_remainder_le ha x s).trans ?_
    unfold normalMajorant
    exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
  · exact norm_saddleContour_cauchy_normal_remainder_le ha hε
      (admissibleDisplacement_abs_le ε) x s

private def saddleNormalIntegral (a : ℝ) (f : RealLineL2) (ε x : ℝ) : ℂ :=
  ∫ s : ℝ, curvedCauchyNormalRemainder (saddleContour a) (saddleContourDeriv a)
    x (admissibleDisplacement ε) s * f s

private lemma norm_saddleNormalIntegral_le {a : ℝ} (ha : 0 < a) (f : RealLineL2) (ε : ℝ) :
    ∀ᵐ x ∂volume, ‖saddleNormalIntegral a f ε x‖ ≤ ∫ s, normalMajorant x s * ‖f s‖ := by
  filter_upwards [(normalMajorant_integrable_and_memLp f).1] with x hx
  apply norm_integral_le_of_norm_le hx
  exact .of_forall (fun s => by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (norm_saddleNormalKernel_le ha ε x s) (norm_nonneg _))

private lemma saddleNormalIntegral_memLp {a : ℝ} (ha : 0 < a) (f : RealLineL2) (ε : ℝ) :
    MemLp (saddleNormalIntegral a f ε) 2 volume := by
  have hC := (saddleContour_continuous a).measurable
  have hD := (continuous_saddleContourDeriv a).measurable
  have hF := (Lp.stronglyMeasurable f).measurable
  have hMeas : Measurable (fun p : ℝ × ℝ => curvedCauchyNormalRemainder
      (saddleContour a) (saddleContourDeriv a) p.1 (admissibleDisplacement ε) p.2 * f p.2) := by
    unfold curvedCauchyNormalRemainder
    fun_prop
  exact (normalMajorant_integrable_and_memLp f).2.mono'
    hMeas.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    (norm_saddleNormalIntegral_le ha f ε)

/-- The whole-contour L² integral of the nonsingular displaced remainder. -/
def saddleNormalRemainderL2 {a : ℝ} (ha : 0 < a) (f : RealLineL2) (ε : ℝ) : RealLineL2 :=
  (saddleNormalIntegral_memLp ha f ε).toLp (saddleNormalIntegral a f ε)

/-- For small displacements the L² function is the literal normal remainder. -/
theorem saddleNormalRemainderL2_ae {a : ℝ} (ha : 0 < a) (f : RealLineL2) {ε : ℝ}
    (hε : |ε| ≤ 1 / 2000000) :
    (saddleNormalRemainderL2 ha f ε : ℝ → ℂ) =ᵐ[volume]
      fun x => ∫ s : ℝ, curvedCauchyNormalRemainder (saddleContour a) (saddleContourDeriv a)
        x ε s * f s := by
  have h : admissibleDisplacement ε = ε := ite_eq_left hε
  filter_upwards [(saddleNormalIntegral_memLp ha f ε).coeFn_toLp] with x hx
  change ((saddleNormalIntegral_memLp ha f ε).toLp (saddleNormalIntegral a f ε)) x = _
  rw [hx]
  unfold saddleNormalIntegral
  rw [h]

private lemma tendsto_saddleNormalIntegral {a : ℝ} (ha : 0 < a) (f : RealLineL2) :
    ∀ᵐ x ∂volume, Tendsto (fun ε => saddleNormalIntegral a f ε x) (𝓝[≠] (0 : ℝ))
      (𝓝 (saddleNormalIntegral a f 0 x)) := by
  filter_upwards [(normalMajorant_integrable_and_memLp f).1] with x hx
  apply tendsto_integral_filter_of_dominated_convergence (fun s => normalMajorant x s * ‖f s‖)
  · exact .of_forall fun ε => by
      have hC := (saddleContour_continuous a).measurable
      have hD := (continuous_saddleContourDeriv a).measurable
      have hF := (Lp.stronglyMeasurable f).measurable
      apply Measurable.aestronglyMeasurable
      unfold curvedCauchyNormalRemainder
      fun_prop
  · exact .of_forall fun ε => .of_forall fun s => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (norm_saddleNormalKernel_le ha ε x s) (norm_nonneg _)
  · exact hx
  · filter_upwards [(volume : Measure ℝ).ae_ne x] with s hs
    have hDen : saddleContour a s - saddleContour a x ≠ 0 := by
      have h := saddleContour_global_chord_with_radius ha x s
      exact norm_pos_iff.mp
        ((mul_pos (by positivity) (abs_pos.mpr (sub_ne_zero.mpr hs))).trans_le h)
    have hReal : ((s - x : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (sub_ne_zero.mpr hs)
    have h₁ : Continuous (fun ε : ℝ =>
        saddleContour a s - saddleContour a x - (ε : ℂ) * I * saddleContourDeriv a x) := by fun_prop
    have h₂ : Continuous (fun ε : ℝ => ((s - x : ℝ) : ℂ) - (ε : ℂ) * I) := by fun_prop
    have hDiv : ContinuousAt (fun ε : ℝ => saddleContourDeriv a s /
        (saddleContour a s - saddleContour a x - (ε : ℂ) * I * saddleContourDeriv a x)) 0 :=
      continuousAt_const.div h₁.continuousAt (by simpa using hDen)
    have hInv : ContinuousAt (fun ε : ℝ => (((s - x : ℝ) : ℂ) - (ε : ℂ) * I)⁻¹) 0 :=
      h₂.continuousAt.inv₀ (by simpa using hReal)
    have h := ((hDiv.sub hInv).mul continuousAt_const (g := fun _ : ℝ => f s)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))
    have h₀ : admissibleDisplacement 0 = 0 := by simp [admissibleDisplacement]
    rw [h₀]
    have hT : Tendsto (fun ε => curvedCauchyNormalRemainder
        (saddleContour a) (saddleContourDeriv a) x ε s * f s) (𝓝[≠] (0 : ℝ))
        (𝓝 (curvedCauchyNormalRemainder (saddleContour a) (saddleContourDeriv a) x 0 s * f s)) := h
    apply hT.congr'
    filter_upwards [admissibleDisplacement_eventually_eq] with ε hε
    rw [hε]
    rfl

/-- Both normal approaches converge strongly in the whole-line L² space. -/
theorem tendsto_saddleNormalRemainderL2 {a : ℝ} (ha : 0 < a) (f : RealLineL2) :
    Tendsto (saddleNormalRemainderL2 ha f) (𝓝[≠] (0 : ℝ))
      (𝓝 (saddleNormalRemainderL2 ha f 0)) := by
  let D := saddleNormalIntegral a f
  let hD := saddleNormalIntegral_memLp ha f
  let C := fun x => ∫ s, normalMajorant x s * ‖f s‖
  have hC : MemLp (fun x => 2 * C x) 2 volume :=
    (normalMajorant_integrable_and_memLp f).2.const_mul 2
  change Tendsto (fun ε => (hD ε).toLp (D ε)) (𝓝[≠] (0 : ℝ)) (𝓝 ((hD 0).toLp (D 0)))
  apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' D hD (D 0) (hD 0)).mpr
  have hDiff (ε : ℝ) : ∀ᵐ x ∂volume, ‖D ε x - D 0 x‖ ≤ 2 * C x := by
    filter_upwards [norm_saddleNormalIntegral_le ha f ε, norm_saddleNormalIntegral_le ha f 0]
      with x hx hy
    exact (norm_sub_le _ _).trans (by dsimp [C]; linarith)
  have hInt : Tendsto (fun ε : ℝ => ∫⁻ x, ‖D ε x - D 0 x‖ₑ ^ (2 : ℝ))
      (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    have hFin : (∫⁻ x, ‖2 * C x‖ₑ ^ (2 : ℝ)) ≠ ⊤ := by
      simpa only [ENNReal.toReal_ofNat] using
        (lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top (p := (2 : ℝ≥0∞))
          (by norm_num) (by norm_num) hC.eLpNorm_lt_top).ne
    have h := tendsto_lintegral_filter_of_dominated_convergence' (μ := (volume : Measure ℝ))
      (f := fun _ : ℝ => 0) (fun x : ℝ => ‖2 * C x‖ₑ ^ (2 : ℝ))
      (.of_forall fun ε => ENNReal.continuous_rpow_const.measurable.comp_aemeasurable
        ((hD ε).sub (hD 0)).aestronglyMeasurable.enorm)
      (.of_forall fun ε => (hDiff ε).mono fun x hx => by
        apply ENNReal.rpow_le_rpow _ (by norm_num)
        change ‖D ε x - D 0 x‖ₑ ≤ ‖2 * C x‖ₑ
        exact ((ofReal_norm _).symm.trans_le
          (ENNReal.ofReal_le_ofReal (hx.trans (le_abs_self _)))).trans_eq
            (by rw [← Real.norm_eq_abs, ofReal_norm]))
      hFin ((tendsto_saddleNormalIntegral ha f).mono fun x hx => by
        have h := continuous_enorm.continuousAt.tendsto.comp (hx.sub_const (D 0 x))
        simpa [Function.comp_def, D] using h.ennrpow_const (2 : ℝ))
    simpa only [lintegral_zero, Function.comp_def, Pi.sub_apply] using h
  have hNorm (ε : ℝ) :
      eLpNorm (D ε - D 0) 2 volume = (∫⁻ x, ‖D ε x - D 0 x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)
      ((hD ε).sub (hD 0)).aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat, Pi.sub_apply, D]
  change Tendsto (fun ε => eLpNorm (D ε - D 0) 2 volume) (𝓝[≠] (0 : ℝ)) (𝓝 0)
  rw [show (fun ε => eLpNorm (D ε - D 0) 2 volume) = _ from funext hNorm]
  simpa using hInt.ennrpow_const (1 / 2 : ℝ)

end WP.Analysis.PainleveKapaevSaddleActual
