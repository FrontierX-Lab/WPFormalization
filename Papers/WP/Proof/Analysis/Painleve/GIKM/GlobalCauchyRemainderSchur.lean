import Papers.WP.Proof.Analysis.Painleve.GIKM.CurvedJunctionCauchyL2

/-! Weighted bounds for a globally regular Cauchy remainder on the real parameter line. -/

noncomputable section
set_option autoImplicit false

namespace WP.Analysis.PainleveCauchyActual

open Complex Filter MeasureTheory Set
open scoped ENNReal

private lemma lintegral_even_from_positive {F : ℝ → ℝ≥0∞}
    (hEven : ∀ t : ℝ, F (-t) = F t) (hZero : F 0 = 0) :
    (∫⁻ t : ℝ, F t) = 2 * ∫⁻ t : ℝ in Ioi 0, F t := by
  have hMeasure := (Measure.measurePreserving_neg (volume : Measure ℝ)).restrict_preimage_emb
    (Homeomorph.neg ℝ).measurableEmbedding (Ici 0)
  have hSet : (fun t : ℝ => -t) ⁻¹' Ici 0 = Iic 0 := by
    ext t
    simp
  have hNeg : (∫⁻ t : ℝ in Iic 0, F t) = ∫⁻ t : ℝ in Ici 0, F t := by
    simpa only [hSet, hEven] using
      hMeasure.lintegral_comp_emb (Homeomorph.neg ℝ).measurableEmbedding F
  have hPos : (∫⁻ t : ℝ in Ici 0, F t) = ∫⁻ t : ℝ in Ioi 0, F t := by
    rw [← lintegral_indicator measurableSet_Ici, ← lintegral_indicator measurableSet_Ioi]
    apply lintegral_congr
    intro t
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · simp [indicator_of_notMem, ht.not_ge, ht.not_gt]
    · simp [hZero]
    · simp [indicator_of_mem, ht, ht.le]
  have hDecomp := Measure.restrict_add_restrict_compl (μ := (volume : Measure ℝ))
    (measurableSet_Ioi (a := (0 : ℝ)))
  calc
    _ = ∫⁻ t : ℝ, F t ∂((volume : Measure ℝ).restrict (Ioi 0) + volume.restrict (Ioi 0)ᶜ) := by
      rw [hDecomp]
    _ = (∫⁻ t : ℝ in Ioi 0, F t) + ∫⁻ t : ℝ in Ioi 0, F t := by
      rw [lintegral_add_measure, compl_Ioi, hNeg, hPos]
    _ = _ := by rw [two_mul]

private def lineRemainderWeight (s : ℝ) : ℝ≥0∞ := inverseRootWeight |s|

private lemma measurable_lineRemainderWeight : Measurable lineRemainderWeight := by
  unfold lineRemainderWeight inverseRootWeight
  fun_prop

private lemma lineRemainderWeight_zero : lineRemainderWeight 0 = 0 := by
  simp [lineRemainderWeight, inverseRootWeight]

private lemma lineRemainderWeight_inverse_sum_le {s A : ℝ} (hs : s ≠ 0) (hA : 0 ≤ A) :
    (∫⁻ t : ℝ, ENNReal.ofReal (A / (1 + |s| + |t|)) * lineRemainderWeight t) ≤
      ENNReal.ofReal (2 * A * Real.pi) * lineRemainderWeight s := by
  have hs' : 0 < |s| := abs_pos.mpr hs
  have hMeas : Measurable (fun t : ℝ => ENNReal.ofReal ((Real.sqrt t)⁻¹ / (|s| + t))) := by
    fun_prop
  rw [lintegral_even_from_positive (fun t => by simp [lineRemainderWeight, abs_neg])
    (by simp [lineRemainderWeight_zero])]
  have hPos : (∫⁻ t : ℝ in Ioi 0, ENNReal.ofReal (A / (1 + |s| + |t|)) * lineRemainderWeight t) ≤
      ENNReal.ofReal (A * Real.pi) * lineRemainderWeight s := calc
    _ ≤ ∫⁻ t : ℝ in Ioi 0, ENNReal.ofReal A *
          ENNReal.ofReal ((Real.sqrt t)⁻¹ / (|s| + t)) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
      have ht' : 0 < t := ht
      have hst : 0 < |s| + t := add_pos hs' ht'
      have hPos' : 0 ≤ 1 + |s| + t := by positivity
      rw [lineRemainderWeight, inverseRootWeight, show |t| = t from abs_of_pos ht,
        ← ENNReal.ofReal_mul hA, ← ENNReal.ofReal_mul (div_nonneg hA hPos')]
      apply ENNReal.ofReal_le_ofReal
      calc
        _ ≤ (A / (|s| + t)) * (Real.sqrt t)⁻¹ :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hA hst (by linarith))
            (inv_nonneg.mpr (Real.sqrt_nonneg _))
        _ = _ := by ring
    _ = _ := by rw [lintegral_const_mul _ hMeas, lintegral_inverse_sum_weight hs',
      ENNReal.ofReal_mul hA, mul_assoc]; rfl
  refine (mul_le_mul_right hPos (2 : ℝ≥0∞)).trans_eq ?_
  rw [ENNReal.ofReal_mul (mul_nonneg (by norm_num) hA),
    ENNReal.ofReal_mul (by norm_num : 0 ≤ (2 : ℝ)), ENNReal.ofReal_mul hA, ENNReal.ofReal_ofNat]
  ac_rfl

private theorem inverse_combined_radius_kernel_positive_square_on {S T : Set ℝ}
    (hS : MeasurableSet S) (hT : MeasurableSet T) {K : ℝ × ℝ → ℂ} {f : ℝ → ℂ} {A : ℝ}
    (hK : Measurable K) (hf : Measurable f) (hA : 0 ≤ A)
    (hB : ∀ s ∈ S, ∀ t ∈ T, ‖K (s, t)‖ ≤ A / (1 + |s| + |t|)) :
    (∫⁻ s : ℝ in S, (∫⁻ t : ℝ in T, ‖K (s, t) * f t‖ₑ) ^ (2 : ℕ)) ≤
      ENNReal.ofReal (2 * A * Real.pi) ^ (2 : ℕ) * ∫⁻ t : ℝ in T, ‖f t‖ₑ ^ (2 : ℕ) := by
  let μ := (volume : Measure ℝ).restrict S
  let ν := (volume : Measure ℝ).restrict T
  let H := fun p : ℝ × ℝ => ‖K p‖ₑ
  let C := ENNReal.ofReal (2 * A * Real.pi)
  have hMs : ∀ᵐ s ∂μ, s ∈ S := ae_restrict_mem hS
  have hMt : ∀ᵐ t ∂ν, t ∈ T := ae_restrict_mem hT
  have hNs : ∀ᵐ s ∂μ, s ≠ 0 := μ.ae_ne 0
  have hNt : ∀ᵐ t ∂ν, t ≠ 0 := ν.ae_ne 0
  have h₀ : ∀ᵐ t ∂ν, lineRemainderWeight t ≠ 0 :=
    hNt.mono fun t ht =>
      (ENNReal.ofReal_pos.mpr (inv_pos.mpr (Real.sqrt_pos.mpr (abs_pos.mpr ht)))).ne'
  have h₁ : ∀ᵐ t ∂ν, lineRemainderWeight t ≠ ⊤ := .of_forall fun _ => ENNReal.ofReal_ne_top
  have hRow : ∀ᵐ s ∂μ, (∫⁻ t, H (s, t) * lineRemainderWeight t ∂ν) ≤ C * lineRemainderWeight s := by
    filter_upwards [hMs, hNs] with s hs hs₀
    calc
      _ ≤ ∫⁻ t, ENNReal.ofReal (A / (1 + |s| + |t|)) * lineRemainderWeight t ∂ν := by
        apply lintegral_mono_ae
        filter_upwards [hMt] with t ht
        exact mul_le_mul_left
          ((ofReal_norm _).symm.trans_le (ENNReal.ofReal_le_ofReal (hB s hs t ht))) _
      _ ≤ _ := (lintegral_mono' Measure.restrict_le_self le_rfl).trans
        (lineRemainderWeight_inverse_sum_le hs₀ hA)
  have hCol : ∀ᵐ t ∂ν, (∫⁻ s, lineRemainderWeight s * H (s, t) ∂μ) ≤ C * lineRemainderWeight t := by
    filter_upwards [hMt, hNt] with t ht ht₀
    calc
      _ ≤ ∫⁻ s, ENNReal.ofReal (A / (1 + |t| + |s|)) * lineRemainderWeight s ∂μ := by
        apply lintegral_mono_ae
        filter_upwards [hMs] with s hs
        rw [mul_comm (lineRemainderWeight s), add_right_comm]
        exact mul_le_mul_left
          ((ofReal_norm _).symm.trans_le (ENNReal.ofReal_le_ofReal (hB s hs t ht))) _
      _ ≤ _ := (lintegral_mono' Measure.restrict_le_self le_rfl).trans
        (lineRemainderWeight_inverse_sum_le ht₀ hA)
  have hSchur := lintegral_square_schur μ ν hK.enorm measurable_lineRemainderWeight
    measurable_lineRemainderWeight hf.enorm h₀ h₁ hRow hCol
  simpa only [pow_two, C, μ, ν, H, enorm_mul] using hSchur

private theorem inverse_combined_radius_kernel_positive_square {K : ℝ × ℝ → ℂ} {f : ℝ → ℂ} {A : ℝ}
    (hK : Measurable K) (hf : Measurable f) (hA : 0 ≤ A)
    (hB : ∀ s t, ‖K (s, t)‖ ≤ A / (1 + |s| + |t|)) :
    (∫⁻ s : ℝ, (∫⁻ t : ℝ, ‖K (s, t) * f t‖ₑ) ^ (2 : ℕ)) ≤
      ENNReal.ofReal (2 * A * Real.pi) ^ (2 : ℕ) * ∫⁻ t : ℝ, ‖f t‖ₑ ^ (2 : ℕ) := by
  simpa only [Measure.restrict_univ] using
    inverse_combined_radius_kernel_positive_square_on
      (S := univ) (T := univ) MeasurableSet.univ MeasurableSet.univ hK hf hA
      (fun s _ t _ => hB s t)

/-- A remainder dominated by the inverse combined radius has an L² bound
on the entire original real parameter line. -/
theorem inverse_combined_radius_kernel_lintegral_square {K : ℝ × ℝ → ℂ} {f : ℝ → ℂ} {A : ℝ}
    (hK : Measurable K) (hf : Measurable f) (hA : 0 ≤ A)
    (hB : ∀ s t, ‖K (s, t)‖ ≤ A / (1 + |s| + |t|)) :
    (∫⁻ s : ℝ, ‖∫ t : ℝ, K (s, t) * f t‖ₑ ^ (2 : ℕ)) ≤
      ENNReal.ofReal (2 * A * Real.pi) ^ (2 : ℕ) * ∫⁻ t : ℝ, ‖f t‖ₑ ^ (2 : ℕ) := by
  refine le_trans ?_ (inverse_combined_radius_kernel_positive_square hK hf hA hB)
  apply lintegral_mono
  intro s
  exact pow_le_pow_left' (enorm_integral_le_lintegral_enorm (fun t => K (s, t) * f t)) 2

private lemma eLpNorm_two_eq_square_lintegral {μ : Measure ℝ} {b : ℝ → ℂ}
    (hb : AEStronglyMeasurable b μ) :
    eLpNorm b 2 μ = (∫⁻ t : ℝ, ‖b t‖ₑ ^ (2 : ℕ) ∂μ) ^ (1 / 2 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hb]
  simp only [ENNReal.toReal_ofNat, show ∀ z : ℝ≥0∞, z ^ (2 : ℝ) = z ^ (2 : ℕ) from
    fun z => ENNReal.rpow_natCast z 2]

/-- The inverse combined-radius estimate controls the original integral when either
contour component is restricted to a measurable part of its real parameter line. -/
theorem inverse_combined_radius_kernel_memLp_on {S T : Set ℝ}
    (hS : MeasurableSet S) (hT : MeasurableSet T) {K : ℝ × ℝ → ℂ} {f : ℝ → ℂ} {A : ℝ}
    (hK : Measurable K) (hf : Measurable f) (hf₂ : MemLp f 2 (volume.restrict T)) (hA : 0 ≤ A)
    (hB : ∀ s ∈ S, ∀ t ∈ T, ‖K (s, t)‖ ≤ A / (1 + |s| + |t|)) :
    let g := fun s => ∫ t : ℝ in T, K (s, t) * f t
    (∀ᵐ s ∂volume.restrict S, IntegrableOn (fun t => K (s, t) * f t) T) ∧
      MemLp g 2 (volume.restrict S) ∧
        eLpNorm g 2 (volume.restrict S) ≤ ENNReal.ofReal (2 * A * Real.pi) *
          eLpNorm f 2 (volume.restrict T) := by
  let μ := (volume : Measure ℝ).restrict S
  let ν := (volume : Measure ℝ).restrict T
  let C := ENNReal.ofReal (2 * A * Real.pi)
  let F := fun p : ℝ × ℝ => K p * f p.2
  let g := fun s => ∫ t, F (s, t) ∂ν
  have hF : Measurable F := hK.mul (hf.comp measurable_snd)
  have hg : StronglyMeasurable g := hF.stronglyMeasurable.integral_prod_right'
  have hfin : (∫⁻ t : ℝ, ‖f t‖ₑ ^ (2 : ℕ) ∂ν) < ⊤ := by
    have h := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top (p := (2 : ℝ≥0∞))
      (by norm_num) (by norm_num) hf₂.eLpNorm_lt_top
    simpa only [ENNReal.toReal_ofNat, show ∀ z : ℝ≥0∞, z ^ (2 : ℝ) = z ^ (2 : ℕ) from
      fun z => ENNReal.rpow_natCast z 2] using h
  have hSquare : (∫⁻ s : ℝ, (∫⁻ t : ℝ, ‖F (s, t)‖ₑ ∂ν) ^ (2 : ℕ) ∂μ) ≤
      C ^ (2 : ℕ) * ∫⁻ t : ℝ, ‖f t‖ₑ ^ (2 : ℕ) ∂ν :=
    inverse_combined_radius_kernel_positive_square_on hS hT hK hf hA hB
  have hPositive := hSquare.trans_lt
    (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) hfin)
  have hInt : ∀ᵐ s ∂μ, Integrable (fun t => F (s, t)) ν := by
    have hRows : Measurable (fun s => ∫⁻ t, ‖F (s, t)‖ₑ ∂ν) := hF.enorm.lintegral_prod_right'
    filter_upwards [ae_lt_top (hRows.pow_const (2 : ℕ)) hPositive.ne] with s hs
    have hRow : (∫⁻ t, ‖F (s, t)‖ₑ ∂ν) < ⊤ := by
      contrapose! hs
      simp [top_le_iff.mp hs]
    exact ⟨(hF.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable, hRow⟩
  have hBound : (∫⁻ s, ‖g s‖ₑ ^ (2 : ℕ) ∂μ) ≤ C ^ (2 : ℕ) * ∫⁻ t, ‖f t‖ₑ ^ (2 : ℕ) ∂ν := by
    exact (lintegral_mono (fun s => pow_le_pow_left' (enorm_integral_le_lintegral_enorm
      (μ := ν) (fun t => F (s, t))) 2)).trans hSquare
  have hLe : eLpNorm g 2 μ ≤ C * eLpNorm f 2 ν := by
    rw [eLpNorm_two_eq_square_lintegral (μ := μ) hg.aestronglyMeasurable,
      eLpNorm_two_eq_square_lintegral (μ := ν) hf₂.aestronglyMeasurable]
    have h := ENNReal.rpow_le_rpow hBound (by norm_num : 0 ≤ (1 / 2 : ℝ))
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_natCast,
      ← ENNReal.rpow_mul] at h
    simpa [C, g, F] using h
  have hgMem : MemLp g 2 μ :=
    hLe.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf₂.eLpNorm_lt_top)
  exact And.intro hInt (And.intro hgMem hLe)

/-- An L² density gives the literal remainder integral almost everywhere and
its L² norm satisfies the same whole-line Schur bound. -/
theorem inverse_combined_radius_kernel_memLp {K : ℝ × ℝ → ℂ} {f : ℝ → ℂ} {A : ℝ}
    (hK : Measurable K) (hf : Measurable f) (hf₂ : MemLp f 2 volume) (hA : 0 ≤ A)
    (hB : ∀ s t, ‖K (s, t)‖ ≤ A / (1 + |s| + |t|)) :
    let g := fun s => ∫ t : ℝ, K (s, t) * f t
    (∀ᵐ s ∂volume, Integrable (fun t => K (s, t) * f t) volume) ∧
      MemLp g 2 volume ∧
        eLpNorm g 2 volume ≤ ENNReal.ofReal (2 * A * Real.pi) * eLpNorm f 2 volume := by
  have hf₂' : MemLp f 2 (volume.restrict univ) := by simpa only [Measure.restrict_univ] using hf₂
  simpa only [Measure.restrict_univ, integrableOn_univ] using
    inverse_combined_radius_kernel_memLp_on (S := univ) (T := univ)
      MeasurableSet.univ MeasurableSet.univ hK hf hf₂' hA (fun s _ t _ => hB s t)

end WP.Analysis.PainleveCauchyActual
