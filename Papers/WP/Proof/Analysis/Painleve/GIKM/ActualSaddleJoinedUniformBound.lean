import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualSaddleJoinedRegularity
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualSaddleModeTailCoefficientBound
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualSaddleRecessiveODETail

/-! Uniform bounds for the first columns of the two actual frames on their original joined arms. -/

noncomputable section
set_option autoImplicit false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex Filter Matrix Set PainleveInfinityActual PainleveKapaevActual
open PainleveSpectralConeActual PainleveVerticalActual PainleveLowerActual
open scoped Topology Matrix.Norms.Elementwise

private theorem bddAbove_max_norm_image_tail {u v : ℝ → ℂ}
    (hU : ContinuousOn u (Ici 1)) (hV : ContinuousOn v (Ici 1))
    (hu : Tendsto u atTop (𝓝 1)) (hv : Tendsto v atTop (𝓝 0)) :
    BddAbove ((fun t => max ‖u t‖ ‖v t‖) '' Ici (1 : ℝ)) := by
  have ht : ∀ᶠ t in atTop, max ‖u t‖ ‖v t‖ < (2 : ℝ) := by
    have hu' : Tendsto (fun t => ‖u t‖) atTop (𝓝 (1 : ℝ)) := by
      simpa only [norm_one] using hu.norm
    have hv' : Tendsto (fun t => ‖v t‖) atTop (𝓝 (0 : ℝ)) := by
      simpa only [norm_zero] using hv.norm
    filter_upwards [hu'.eventually_lt_const (by norm_num : (1 : ℝ) < 2),
      hv'.eventually_lt_const (by norm_num : (0 : ℝ) < 2)] with t h1 h2 using max_lt h1 h2
  obtain ⟨T, hT⟩ := eventually_atTop.1 ht
  have hCompact := isCompact_Icc.image_of_continuousOn
    ((hU.norm.sup' hV.norm).mono (Icc_subset_Ici_self : Icc (1 : ℝ) T ⊆ Ici 1))
  obtain ⟨B, hB⟩ := hCompact.bddAbove
  refine ⟨max B 2, ?_⟩
  rintro _ ⟨t, h1, rfl⟩
  by_cases h : t ≤ T
  · exact (hB ⟨t, ⟨h1, h⟩, rfl⟩).trans (le_max_left _ _)
  · exact (hT t (le_of_not_ge h)).le.trans (le_max_right _ _)

/-- For the original normalized first columns, both tail coordinates are uniformly bounded. -/
theorem eventually_originalSaddleJoined_first_column_bound {Q θ R σ : ℝ}
    (hQ : 1 ≤ Q) (hR : 24 ≤ R) (hθ : 0 < θ) (hθ' : θ < 2 * Real.pi / 5)
    (hc : Real.cos (5 * θ / 2) ≤ -(1 / 2)) (hSqrt : Q ≤ Real.sqrt R)
    (hJoin : spectralConeRay R θ = saddleContour 1 (-Q)) (hσ : σ = 1 ∨ σ = -1) :
    ∀ᶠ a : ℝ in atTop, ∀ t : ℝ, 1 ≤ t →
      ‖originalSaddleJoinedMatrix a Q θ R σ t 0 0‖ ≤ 2 ∧
      ‖originalSaddleJoinedMatrix a Q θ R σ t 1 0‖ ≤ 1 := by
  obtain ⟨C, hC, hRates⟩ := exists_actualSaddleSpectralData_uniform_rates
  let L := max 180 (2 * (Real.sqrt R + 1))
  let D₀ := L * (64 * C)
  let K := D₀ + L
  have hL : 0 < L := (by norm_num : (0 : ℝ) < 180).trans_le (le_max_left _ _)
  have hD₀ : 0 ≤ D₀ := by dsimp [D₀]; positivity
  have hK : 0 ≤ K := add_nonneg hD₀ hL.le
  filter_upwards [hRates, eventually_ge_atTop (2 : ℝ), eventually_ge_atTop (4 * C),
    eventually_ge_atTop (4 * D₀), eventually_ge_atTop (4 * (K + 1)),
    eventually_ge_atTop (4 * K * (K + 1)),
    eventually_originalSaddleJoined_matrix_hasDerivWithinAt hR hθ hθ' hσ hSqrt hJoin,
    eventually_originalSaddleJoined_matrix_continuousOn hR hθ hθ' hσ hSqrt hJoin]
    with a hData ha hCA haD haK haKD hMat hCont
  let D := D₀ / a ^ 2
  let β := 2 * saddleVolterraScale a
  let u (t : ℝ) := originalSaddleJoinedMatrix a Q θ R σ t 0 0
  let v (t : ℝ) := originalSaddleJoinedMatrix a Q θ R σ t 1 0
  let G (t : ℝ) := kapaevG a (saddleJoinedPath a Q θ R σ t)
  let G' := originalSaddleJoinedPhaseDerivative a Q θ R σ
  let W := originalSaddleJoinedResidual a Q θ R σ
  have ha₀ : 0 < a := by linarith
  have ha₁ : 1 ≤ a := by linarith
  have ha2 : a ≤ a ^ 2 := by nlinarith [mul_nonneg ha₀.le (sub_nonneg.mpr ha₁)]
  have hS : 1 ≤ Real.sqrt a := (Real.le_sqrt (by norm_num) ha₀.le).2 (by linarith)
  have hβa : a ≤ β := by
    calc
      a ≤ a ^ 2 * Real.sqrt a := ha2.trans (le_mul_of_one_le_right (by positivity) hS)
      _ ≤ β := by
        change a ^ 2 * Real.sqrt a ≤ 2 * (a ^ 2 * Real.sqrt a)
        linarith only [show 0 ≤ a ^ 2 * Real.sqrt a by positivity]
  have hβ : 0 < β := ha₀.trans_le hβa
  have hD : 0 ≤ D := div_nonneg hD₀ (sq_nonneg a)
  have hDS : D ≤ 1 / 4 := (div_le_iff₀ (sq_pos_of_pos ha₀)).2 (by linarith)
  have hD₁ : D ≤ D₀ := div_le_self hD₀ (ha₁.trans ha2)
  have hS₁ : D + K * (K + D) / (5 * β) ≤ 1 / 2 := by
    have h : K * (K + D) / (5 * β) ≤ 1 / 4 := by
      apply (div_le_iff₀ (by positivity : 0 < 5 * β)).2
      have h' := mul_le_mul_of_nonneg_left (show K + D ≤ K + 1 by linarith) hK
      linarith
    linarith
  have hS₂ : (K + D) / β ≤ 1 / 2 := by
    apply (div_le_iff₀ hβ).2
    linarith
  have hCoeff (t : ℝ) (ht : 1 ≤ t) (i j : Fin 2) :
      ‖W t i j‖ ≤ D / t ^ 2 + if i = j then 0 else (L / 2) / t := by
    let z := saddleJoinedPath a Q θ R σ t
    have ht₀ : 0 < t := by linarith
    have hz := saddleJoinedPath_shift_mem_slit (Q := Q) (R := R) (t := t) ha₀ hθ hθ' hσ
    obtain ⟨hA, hB⟩ := saddleJoinedPath_turning_gaps (θ := θ) ha₀ hR hSqrt hσ ht
    have hDB := saddleJoinedPath_spectral_gap (θ := θ) ha₀ hR hSqrt hσ ht
    have hRt : 1 ≤ Real.sqrt (a / 2) := (Real.le_sqrt (by norm_num) (by positivity)).2 (by linarith)
    have hGap : a * t ^ 3 ≤ ‖saddleSpectralModelEigenvalue a z‖ := by
      apply le_trans _ hDB
      exact mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right ha₀.le hRt) (by positivity)
    have hR' := norm_originalSaddleModeResidual_le ha hC.le hCA ht hA hB hGap hz
      hData.2.1 hData.2.2.1 hData.2.2.2 i j
    have hSpeed := saddleJoinedVelocity_bound (θ := θ) (R := R) ha₀ (zero_le_one.trans hQ) ht hσ
    change ‖saddleJoinedVelocity a Q θ R σ t * originalSaddleModeResidual a z i j‖ ≤ _
    rw [norm_mul]
    refine (mul_le_mul hSpeed hR' (norm_nonneg _) (by change 0 ≤ L * a * t; positivity)).trans_eq ?_
    change L * a * t * _ = _
    by_cases hij : i = j <;> simp only [if_pos, if_neg, hij] <;> dsimp [D, D₀] <;>
      field_simp [ha₀.ne', ht₀.ne'] <;> ring
  have hDiag (t : ℝ) (ht : 1 ≤ t) : ‖W t 0 0‖ ≤ D / t ^ 2 ∧ ‖W t 1 1‖ ≤ D / t ^ 2 :=
    ⟨by simpa using hCoeff t ht 0 0, by simpa using hCoeff t ht 1 1⟩
  have hOffBound (t : ℝ) (ht : 1 ≤ t) : D / t ^ 2 + (L / 2) / t ≤ K / t := by
    have ht₀ : 0 < t := by linarith
    have ht2 : t ≤ t ^ 2 := by nlinarith [mul_nonneg ht₀.le (sub_nonneg.mpr ht)]
    have h := div_le_div_of_nonneg_left hD ht₀ ht2
    refine (add_le_add h (le_rfl (a := (L / 2) / t))).trans ?_
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by unfold K; linarith) ht₀.le
  have hOff (t : ℝ) (ht : 1 ≤ t) : ‖W t 0 1‖ ≤ K / t ∧ ‖W t 1 0‖ ≤ K / t := by
    have off (i j : Fin 2) (hne : i ≠ j) : ‖W t i j‖ ≤ K / t := by
      have h := hCoeff t ht i j
      rw [ite_eq_right hne] at h
      exact h.trans (hOffBound t ht)
    exact ⟨off 0 1 (by decide), off 1 0 (by decide)⟩
  have hSec (t s : ℝ) (ht : 1 ≤ t) (hs : t ≤ s) :
      β * t ^ 4 * (s - t) ≤ 2 * (G t - G s).re := by
    have h := saddleJoinedPath_phase_secant ha₀ hQ hR hθ hθ' hc hSqrt hJoin hσ ht hs
    simpa only [β, mul_assoc, Complex.sub_re, G] using mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 2)
  have hU (t : ℝ) (ht : 1 ≤ t) :
      HasDerivWithinAt u (W t 0 0 * u t + W t 0 1 * v t) (Ici t) t := by
    have h := hasDerivWithinAt_pi.mp (hasDerivWithinAt_pi.mp (hMat t ht) 0) 0
    simpa [u, v, W, G', sigma3, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply] using h
  have hV (t : ℝ) (ht : 1 ≤ t) :
      HasDerivWithinAt v (-2 * G' t * v t + (W t 1 0 * u t + W t 1 1 * v t)) (Ici t) t := by
    have h := hasDerivWithinAt_pi.mp (hasDerivWithinAt_pi.mp (hMat t ht) 1) 0
    apply h.congr_deriv
    simp [u, v, W, G', sigma3, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply]
    ring
  have hGc (t : ℝ) : HasDerivWithinAt G (G' t) (Ici t) t :=
    originalSaddleJoined_phase_hasDerivWithinAt ha₀ (by linarith) hθ hθ' hσ hJoin
  obtain ⟨hu, hv⟩ := originalSaddleJoined_first_column_tendsto ha₀ hData.1 ⟨hθ, hθ'⟩ hσ
  have hCu : ContinuousOn u (Ici 1) :=
    (continuous_apply 0).comp_continuousOn ((continuous_apply 0).comp_continuousOn hCont.1)
  have hCv : ContinuousOn v (Ici 1) :=
    (continuous_apply 0).comp_continuousOn ((continuous_apply 1).comp_continuousOn hCont.1)
  have hM := (measurable_originalSaddleJoined_phase_and_residual (a := a) (by linarith) hσ hJoin).2
  intro t ht
  have h := recessiveODE_uniform_tail_bound hK hD hβ hS₁ hS₂
    (bddAbove_max_norm_image_tail hCu hCv hu hv) ⟨hCu, hCv, hCont.2.continuousOn⟩
    ⟨hM 0 0, hM 0 1, hM 1 0, hM 1 1⟩ hu hv hDiag hOff hSec hU hV (fun t _ => hGc t) t ht
  exact ⟨h.1, h.2.trans (by
    apply (div_le_iff₀ (by positivity : 0 < β * t ^ 5)).2
    have htp : 1 ≤ t ^ 5 := one_le_pow₀ ht
    have hh := le_mul_of_one_le_right hβ.le htp
    have hS' := (div_le_iff₀ hβ).1 hS₂
    linarith)⟩

end WP.Analysis.PainleveKapaevSaddleActual
