import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualSaddleRecessiveVolterraFTC

/-! A normalized recessive differential column satisfies the weighted integral estimates. -/

noncomputable section
set_option autoImplicit false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex MeasureTheory Filter Set
open scoped Topology

private theorem integrable_exp_kernel {m : ℝ} (hm : 0 < m) (t : ℝ) :
    IntegrableOn (fun s : ℝ => Real.exp (-m * (s - t))) (Ioi t) ∧
      (∫ s : ℝ in Ioi t, Real.exp (-m * (s - t))) = m⁻¹ := by
  have h (s : ℝ) : Real.exp (-m * (s - t)) = Real.exp (m * t) * Real.exp (-m * s) := by
    rw [← Real.exp_add]
    congr 1
    ring
  simp_rw [h]
  refine ⟨(integrableOn_exp_mul_Ioi (neg_neg_of_pos hm) t).const_mul _, ?_⟩
  rw [integral_const_mul, integral_exp_mul_Ioi (neg_neg_of_pos hm), neg_div_neg_eq,
    ← mul_div_assoc, ← Real.exp_add, show m * t + -m * t = 0 by ring, Real.exp_zero, one_div]

private theorem integrable_inv_tail {n : ℕ} (hn : 1 < n) {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun s : ℝ => (s ^ n)⁻¹) (Ioi t) := by
  have h (s : ℝ) (hs : s ∈ Ioi t) : s ^ (-(n : ℝ)) = (s ^ n)⁻¹ := by
    rw [Real.rpow_neg (ht.trans hs).le, Real.rpow_natCast]
  exact (integrableOn_Ioi_rpow_of_lt (by exact_mod_cast (show -(n : ℤ) < -1 by omega)) ht).congr_fun h
    measurableSet_Ioi

/-- The actual first-order normalized tail equations imply a uniform bound from their endpoint. -/
theorem recessiveODE_uniform_tail_bound {u v r₁₁ r₁₂ r₂₁ r₂₂ G G' : ℝ → ℂ} {K D β : ℝ}
    (hK : 0 ≤ K) (hD : 0 ≤ D) (hβ : 0 < β)
    (hSmall : D + K * (K + D) / (5 * β) ≤ 1 / 2) (hSmall' : (K + D) / β ≤ 1 / 2)
    (hBdd : BddAbove ((fun t => max ‖u t‖ ‖v t‖) '' Ici (1 : ℝ)))
    (hC : ContinuousOn u (Ici 1) ∧ ContinuousOn v (Ici 1) ∧ ContinuousOn G (Ici 1))
    (hMeas : Measurable r₁₁ ∧ Measurable r₁₂ ∧ Measurable r₂₁ ∧ Measurable r₂₂)
    (hLimU : Tendsto u atTop (𝓝 1)) (hLimV : Tendsto v atTop (𝓝 0))
    (hDiag : ∀ t : ℝ, 1 ≤ t → ‖r₁₁ t‖ ≤ D / t ^ 2 ∧ ‖r₂₂ t‖ ≤ D / t ^ 2)
    (hOff : ∀ t : ℝ, 1 ≤ t → ‖r₁₂ t‖ ≤ K / t ∧ ‖r₂₁ t‖ ≤ K / t)
    (hSec : ∀ t s : ℝ, 1 ≤ t → t ≤ s → β * t ^ 4 * (s - t) ≤ 2 * (G t - G s).re)
    (hU : ∀ t : ℝ, 1 ≤ t → HasDerivWithinAt u (r₁₁ t * u t + r₁₂ t * v t) (Ici t) t)
    (hV : ∀ t : ℝ, 1 ≤ t →
      HasDerivWithinAt v (-2 * G' t * v t + (r₂₁ t * u t + r₂₂ t * v t)) (Ici t) t)
    (hG : ∀ t : ℝ, 1 ≤ t → HasDerivWithinAt G (G' t) (Ici t) t) :
    ∀ t : ℝ, 1 ≤ t → ‖u t‖ ≤ 2 ∧ ‖v t‖ ≤ (2 * (K + D)) / (β * t ^ 5) := by
  let E (t s : ℝ) := Complex.exp (2 * (G s - G t))
  obtain ⟨M, hM⟩ := hBdd
  have hM' (t : ℝ) (ht : 1 ≤ t) : max ‖u t‖ ‖v t‖ ≤ M := hM ⟨t, ht, rfl⟩
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans ((le_max_left _ _).trans (hM' 1 le_rfl))
  have hE (t s : ℝ) (ht : 1 ≤ t) (hts : t < s) :
      ‖E t s‖ ≤ Real.exp (-(β * t ^ 4) * (s - t)) := by
    change ‖Complex.exp (2 * (G s - G t))‖ ≤ _
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    have h := hSec t s ht hts.le
    simp only [Complex.mul_re, Complex.sub_re, re_ofNat, im_ofNat, zero_mul, sub_zero] at *
    linarith
  have hVInt (t : ℝ) (ht : 1 ≤ t) :
      (v t = -(∫ s : ℝ in Ioi t, E t s * (r₂₁ s * u s + r₂₂ s * v s))) ∧
        ‖v t‖ ≤ ((K + D) * M) / (β * t ^ 5) := by
    let A := (K + D) * M / t
    have ht₀ : 0 < t := zero_lt_one.trans_le ht
    have hEx := integrable_exp_kernel (by positivity : 0 < β * t ^ 4) t
    let F (s : ℝ) := r₂₁ s * u s + r₂₂ s * v s
    have hSubset : Ioi t ⊆ Ici (1 : ℝ) := fun _ hs => ht.trans hs.le
    have hMu := (hC.1.mono hSubset).aestronglyMeasurable (μ := volume) measurableSet_Ioi
    have hMv := (hC.2.1.mono hSubset).aestronglyMeasurable (μ := volume) measurableSet_Ioi
    have hF : AEStronglyMeasurable F (volume.restrict (Ioi t)) :=
      (hMeas.2.2.1.aestronglyMeasurable.mul hMu).add (hMeas.2.2.2.aestronglyMeasurable.mul hMv)
    have hEC : ContinuousOn (E t) (Ioi t) :=
      Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul
        ((hC.2.2.mono hSubset).sub continuousOn_const))
    have hEmeas := hEC.aestronglyMeasurable (μ := volume) measurableSet_Ioi
    have hDom (s : ℝ) (hs : s ∈ Ioi t) : ‖E t s * F s‖ ≤
        A * Real.exp (-(β * t ^ 4) * (s - t)) := by
      have hs₁ := ht.trans hs.le
      have hs₀ := zero_lt_one.trans_le hs₁
      have hs2 : s ≤ s ^ 2 := by nlinarith [mul_nonneg hs₀.le (sub_nonneg.mpr hs₁)]
      have hA := (hOff s hs₁).2.trans (div_le_div_of_nonneg_left hK ht₀ hs.le)
      have hD' := (hDiag s hs₁).2.trans (div_le_div_of_nonneg_left hD ht₀ (hs.le.trans hs2))
      have hUV := hM' s hs₁
      have hF' : ‖F s‖ ≤ A := calc
        _ ≤ ‖r₂₁ s‖ * ‖u s‖ + ‖r₂₂ s‖ * ‖v s‖ := by simpa only [F, norm_mul] using norm_add_le (r₂₁ s * u s) (r₂₂ s * v s)
        _ ≤ (K / t) * M + (D / t) * M := add_le_add
          (mul_le_mul hA ((le_max_left _ _).trans hUV) (norm_nonneg _) (by positivity))
          (mul_le_mul hD' ((le_max_right _ _).trans hUV) (norm_nonneg _) (by positivity))
        _ = _ := by dsimp [A]; ring
      rw [norm_mul, mul_comm A]
      exact mul_le_mul (hE t s ht hs) hF' (norm_nonneg _) (Real.exp_pos _).le
    have hIntA := hEx.1.const_mul A
    have hAe := (ae_restrict_iff' (μ := volume) measurableSet_Ioi).mpr (ae_of_all volume hDom)
    have hInt : IntegrableOn (fun s => E t s * F s) (Ioi t) :=
      hIntA.mono' (hEmeas.mul hF) hAe
    have hEV : Tendsto (fun s => E t s * v s) atTop (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      apply squeeze_zero' (g := fun s => ‖v s‖) (Eventually.of_forall fun s => norm_nonneg (E t s * v s))
      · filter_upwards [eventually_gt_atTop t] with s hs
        rw [norm_mul]
        have h₁ : ‖E t s‖ ≤ 1 := (hE t s ht hs).trans
          (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
            (neg_nonpos.mpr (by positivity : 0 ≤ β * t ^ 4)) (sub_nonneg.mpr hs.le)))
        exact mul_le_of_le_one_left (norm_nonneg _) h₁
      · simpa only [norm_zero] using hLimV.norm
    have hId := saddle_recessive_weighted_endpoint_integral
      (hC.2.1.mono fun _ hs => ht.trans hs) (hC.2.2.mono fun _ hs => ht.trans hs)
      (fun s hs => hV s (ht.trans hs)) (fun s hs => hG s (ht.trans hs)) hInt hEV
    refine ⟨hId, ?_⟩
    have hn := MeasureTheory.norm_integral_le_of_norm_le hIntA hAe
    rw [hId, norm_neg]
    refine hn.trans_eq ?_
    rw [integral_const_mul, hEx.2]
    dsimp only [A]
    field_simp [ht₀.ne', hβ.ne']
  have hUeq (t : ℝ) (ht : 1 ≤ t) : u t = 1 - ∫ s : ℝ in Ioi t, r₁₁ s * u s + r₁₂ s * v s := by
    let L := K * ((K + D) * M) / β
    have ht₀ := zero_lt_one.trans_le ht
    have hInt := ((integrable_inv_tail (by decide : 1 < (2 : ℕ)) ht₀).const_mul (D * M)).add
      ((integrable_inv_tail (by decide : 1 < (6 : ℕ)) ht₀).const_mul L)
    let F (s : ℝ) := r₁₁ s * u s + r₁₂ s * v s
    have hSubset : Ioi t ⊆ Ici (1 : ℝ) := fun _ hs => ht.trans hs.le
    have hMu := (hC.1.mono hSubset).aestronglyMeasurable (μ := volume) measurableSet_Ioi
    have hMv := (hC.2.1.mono hSubset).aestronglyMeasurable (μ := volume) measurableSet_Ioi
    have hF : AEStronglyMeasurable F (volume.restrict (Ioi t)) :=
      (hMeas.1.aestronglyMeasurable.mul hMu).add (hMeas.2.1.aestronglyMeasurable.mul hMv)
    have hDom (s : ℝ) (hs : s ∈ Ioi t) : ‖F s‖ ≤ D * M * (s ^ 2)⁻¹ + L * (s ^ 6)⁻¹ := by
      have hs₁ := ht.trans hs.le
      have hs₀ := zero_lt_one.trans_le hs₁
      calc
        _ ≤ ‖r₁₁ s‖ * ‖u s‖ + ‖r₁₂ s‖ * ‖v s‖ := by simpa only [F, norm_mul] using norm_add_le (r₁₁ s * u s) (r₁₂ s * v s)
        _ ≤ (D / s ^ 2) * M + (K / s) * (((K + D) * M) / (β * s ^ 5)) := add_le_add
          (mul_le_mul (hDiag s hs₁).1 ((le_max_left _ _).trans (hM' s hs₁)) (norm_nonneg _) (by positivity))
          (mul_le_mul (hOff s hs₁).1 (hVInt s hs₁).2 (norm_nonneg _) (by positivity))
        _ = _ := by dsimp [L]; field_simp [hβ.ne', hs₀.ne']
    have hIntF := hInt.mono' hF
      ((ae_restrict_iff' (μ := volume) measurableSet_Ioi).mpr (ae_of_all volume hDom))
    exact saddle_recessive_endpoint_integral (hC.1.mono fun _ hs => ht.trans hs)
      (fun s hs => hU s (ht.trans hs)) hIntF hLimU
  exact recessiveVolterra_uniform_bound hK hD hβ hSmall hSmall' ⟨M, hM⟩ hDiag hOff hE hUeq
    (fun t ht => (hVInt t ht).1)

end WP.Analysis.PainleveKapaevSaddleActual
