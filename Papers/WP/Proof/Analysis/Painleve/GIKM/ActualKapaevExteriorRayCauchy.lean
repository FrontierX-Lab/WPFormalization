import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevCircleExteriorJunction

/-! The Cauchy kernels on the two original exterior Airy rays. -/

noncomputable section
set_option autoImplicit false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex MeasureTheory Set PainleveCauchyActual
open scoped ENNReal

/-- Distinct actual Airy sides have different physical ray tangents. -/
theorem kapaevAiryLeftRay_tangents_ne {ε δ : ℝ} (h : ε ≠ δ) :
    kapaevAiryLeftHalfDirection ε ^ 2 ≠ kapaevAiryLeftHalfDirection δ ^ 2 := by
  have hIm (s : ℝ) : ((kapaevAiryLeftHalfDirection s) ^ 2).im = s * Real.sqrt 3 / 2 := by
    rw [pow_two]
    norm_num [kapaevAiryLeftHalfDirection, Complex.mul_re, Complex.mul_im, Complex.add_re,
      Complex.add_im]
    ring
  intro hv
  have hh := congrArg Complex.im hv
  rw [hIm, hIm] at hh
  have hs : Real.sqrt (3 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  exact h ((mul_left_inj' hs).mp (by linarith only [hh]))

/-- The physical affine extension of the original ray has the straight Cauchy ratio. -/
theorem kapaev_exteriorRay_same_ray_kernel {a ε ρ t : ℝ} (ha : 0 < a) (hε : ε ^ 2 = 1)
    (z : ℂ) :
    ((a : ℂ) * kapaevAiryLeftHalfDirection ε ^ 2) /
      (kapaevAiryScaledLeftRay a ε (ρ + t) -
        (a : ℂ) * ((ρ + z) * kapaevAiryLeftHalfDirection ε ^ 2 - 2)) = ((t : ℂ) - z)⁻¹ := by
  let v := kapaevAiryLeftHalfDirection ε ^ 2
  have hv : v ≠ 0 := norm_pos_iff.mp (by rw [norm_kapaevAiryLeftRay_tangent hε]; norm_num)
  have hA : (a : ℂ) * v ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr ha.ne') hv
  have hDen : kapaevAiryScaledLeftRay a ε (ρ + t) - (a : ℂ) * ((ρ + z) * v - 2) =
      ((a : ℂ) * v) * ((t : ℂ) - z) := by
    unfold kapaevAiryScaledLeftRay
    dsimp only [v]
    push_cast
    ring
  change ((a : ℂ) * v) / (kapaevAiryScaledLeftRay a ε (ρ + t) -
    (a : ℂ) * ((ρ + z) * v - 2)) = _
  rw [hDen, div_eq_mul_inv, mul_inv, ← mul_assoc, mul_inv_cancel₀ hA, one_mul]

/-- The original Cauchy cross factor between different exterior rays. -/
def kapaevExteriorRayCrossKernel (a ε δ ρ : ℝ) (p : ℝ × ℝ) : ℂ :=
  ((a : ℂ) * kapaevAiryLeftHalfDirection δ ^ 2) /
    (kapaevAiryScaledLeftRay a δ (ρ + p.2) - kapaevAiryScaledLeftRay a ε (ρ + p.1))

/-- The two outgoing rays start at the actual circle. Keeping both radius offsets
only increases the denominator in the inverse-sum kernel bound. -/
theorem norm_kapaevExteriorRayCrossKernel_le {a ε δ ρ s t : ℝ} (ha : 0 < a)
    (hε : ε ^ 2 = 1) (hδ : δ ^ 2 = 1) (hεδ : ε ≠ δ) (hρ : 0 ≤ ρ) (hs : 0 < s) (ht : 0 < t) :
    ‖kapaevExteriorRayCrossKernel a ε δ ρ (s, t)‖ ≤
      (2 / ‖kapaevAiryLeftHalfDirection ε ^ 2 - kapaevAiryLeftHalfDirection δ ^ 2‖) / (s + t) := by
  let u := kapaevAiryLeftHalfDirection ε ^ 2
  let v := kapaevAiryLeftHalfDirection δ ^ 2
  have hu : ‖u‖ = 1 := norm_kapaevAiryLeftRay_tangent hε
  have hv : ‖v‖ = 1 := norm_kapaevAiryLeftRay_tangent hδ
  have hd : 0 < ‖u - v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (kapaevAiryLeftRay_tangents_ne hεδ))
  have hChord := norm_ray_difference_ge_half_angle hu hv
    (show 0 ≤ ρ + s by positivity) (show 0 ≤ ρ + t by positivity)
  have hIdentity : kapaevAiryScaledLeftRay a ε (ρ + s) - kapaevAiryScaledLeftRay a δ (ρ + t) =
      (a : ℂ) * (((ρ + s : ℝ) : ℂ) * u - ((ρ + t : ℝ) : ℂ) * v) := by
    unfold kapaevAiryScaledLeftRay
    dsimp only [u, v]
    ring
  have hShift : ‖u - v‖ / 2 * (s + t) ≤
      ‖((ρ + s : ℝ) : ℂ) * u - ((ρ + t : ℝ) : ℂ) * v‖ := by
    exact (mul_le_mul_of_nonneg_left (by linarith only [hρ]) (by positivity)).trans hChord
  have hBound := mul_le_mul_of_nonneg_left hShift ha.le
  have hDist : 0 < a * (‖u - v‖ / 2 * (s + t)) := by positivity
  change ‖((a : ℂ) * v) /
    (kapaevAiryScaledLeftRay a δ (ρ + t) - kapaevAiryScaledLeftRay a ε (ρ + s))‖ ≤ _
  rw [norm_div, norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos ha, hv, mul_one,
    norm_sub_rev, hIdentity, norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos ha]
  calc
    _ ≤ a / (a * (‖u - v‖ / 2 * (s + t))) := div_le_div_of_nonneg_left ha.le hDist hBound
    _ = _ := by change _ = (2 / ‖u - v‖) / (s + t); field_simp [ha.ne', hd.ne', (add_pos hs ht).ne']

set_option maxHeartbeats 600000 in
-- The actual restricted kernel and its two radial integrals use the half-line Schur bound.
/-- The literal cross-ray integrals on the two entire original exterior rays obey
an L² bound independent of the matching circle radius. -/
theorem kapaev_exteriorRay_cross_lintegral_square {a ε δ ρ : ℝ} (ha : 0 < a)
    (hε : ε ^ 2 = 1) (hδ : δ ^ 2 = 1) (hεδ : ε ≠ δ) (hρ : 0 ≤ ρ)
    {f : ℝ → ℂ} (hf : Measurable f) :
    (∫⁻ s : ℝ in Ioi 0, ‖∫ t : ℝ in Ioi 0, kapaevExteriorRayCrossKernel a ε δ ρ (s, t) * f t‖ₑ ^
      (2 : ℕ)) ≤ ENNReal.ofReal
        ((2 / ‖kapaevAiryLeftHalfDirection ε ^ 2 - kapaevAiryLeftHalfDirection δ ^ 2‖) * Real.pi) ^
          (2 : ℕ) * ∫⁻ t : ℝ in Ioi 0, ‖f t‖ₑ ^ (2 : ℕ) := by
  have hK : Measurable (kapaevExteriorRayCrossKernel a ε δ ρ) := by
    unfold kapaevExteriorRayCrossKernel kapaevAiryScaledLeftRay
    fun_prop
  exact inverse_sum_kernel_lintegral_square_on
    (S := Ioi 0) (T := Ioi 0) (K := kapaevExteriorRayCrossKernel a ε δ ρ) (f := f)
    measurableSet_Ioi measurableSet_Ioi (fun _ hs => hs) (fun _ ht => ht) (by positivity) hK hf
    (fun _ hs _ ht => norm_kapaevExteriorRayCrossKernel_le ha hε hδ hεδ hρ hs ht)

end WP.Analysis.PainleveKapaevSaddleActual
