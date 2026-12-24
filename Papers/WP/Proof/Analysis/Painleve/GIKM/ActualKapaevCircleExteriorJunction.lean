import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevCircleSaddleCrossKernels
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevSaddleAiryCrossKernels
import Papers.WP.Proof.Analysis.Painleve.GIKM.CurvedJunctionCauchyL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Physical separation at the original exterior-ray matching circle junction. -/

noncomputable section
set_option autoImplicit false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex AddCircle MeasureTheory Set PainleveCauchyActual
open scoped ComplexConjugate ENNReal

private lemma norm_sq_radial_circle_difference {v w : ℂ} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (r R : ℝ) :
    ‖(r : ℂ) * v - (R : ℂ) * w‖ ^ 2 = (r - R) ^ 2 + r * R * ‖v - w‖ ^ 2 := by
  have hV : normSq v = 1 := by rw [normSq_eq_norm_sq, hv, one_pow]
  have hW : normSq w = 1 := by rw [normSq_eq_norm_sq, hw, one_pow]
  have hRe : (((r : ℂ) * v) * conj ((R : ℂ) * w)).re = r * R * (v * conj w).re := by
    rw [map_mul, conj_ofReal]
    have h : ((r : ℂ) * v) * ((R : ℂ) * conj w) = ((r * R : ℝ) : ℂ) * (v * conj w) := by
      push_cast
      ring
    rw [h, re_ofReal_mul]
  simp only [← normSq_eq_norm_sq, normSq_sub, normSq_mul, normSq_ofReal, hV, hW, hRe, mul_one]
  ring

/-- The original exterior ray meets the circle with the exact radial and angular chord bound. -/
theorem kapaev_airyleft_matching_circle_junction_distance {a ε ρ r : ℝ} (ha : 0 < a)
    (hε : ε ^ 2 = 1) (hρ : 0 ≤ ρ) (hr : ρ ≤ r) (θ : AddCircle (1 : ℝ)) :
    a / 2 * (r - ρ + ρ * ‖kapaevAiryLeftHalfDirection ε ^ 2 - fourier 1 θ‖) ≤
      ‖kapaevAiryScaledLeftRay a ε r - kapaevMatchingCircle a (a * ρ) θ‖ := by
  let v := kapaevAiryLeftHalfDirection ε ^ 2
  let w := fourier 1 θ
  have hv : ‖v‖ = 1 := norm_kapaevAiryLeftRay_tangent hε
  have hw : ‖w‖ = 1 := by rw [show w = fourier 1 θ from rfl, fourier_apply, Circle.norm_coe]
  let d := ‖v - w‖
  have hd : 0 ≤ d := norm_nonneg _
  have hrρ : 0 ≤ r - ρ := sub_nonneg.mpr hr
  have h₀ : 0 ≤ (r - ρ + ρ * d) / 2 := by positivity
  have hD : (ρ * d) ^ 2 ≤ r * ρ * d ^ 2 := by
    have hh := mul_le_mul_of_nonneg_right hr (by positivity : 0 ≤ ρ * d ^ 2)
    nlinarith only [hh]
  have hSq := norm_sq_radial_circle_difference hv hw r ρ
  change ‖(r : ℂ) * v - (ρ : ℂ) * w‖ ^ 2 = (r - ρ) ^ 2 + r * ρ * d ^ 2 at hSq
  have hN : (r - ρ + ρ * d) / 2 ≤ ‖(r : ℂ) * v - (ρ : ℂ) * w‖ := by
    by_contra! h
    have hLt := pow_lt_pow_left₀ h (norm_nonneg _) (by norm_num : (2 : ℕ) ≠ 0)
    nlinarith only [hSq, hD, hLt, sq_nonneg (r - ρ - ρ * d)]
  have hg : kapaevAiryScaledLeftRay a ε r - kapaevMatchingCircle a (a * ρ) θ =
      (a : ℂ) * ((r : ℂ) * v - (ρ : ℂ) * w) := by
    unfold kapaevAiryScaledLeftRay kapaevMatchingCircle circleCauchyPoint
    dsimp only [v, w]
    push_cast
    ring
  rw [hg, norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos ha]
  have h := mul_le_mul_of_nonneg_left hN ha.le
  dsimp only [d, v, w] at h
  linarith only [h]

private lemma circleFourier_one_add (x y : AddCircle (1 : ℝ)) :
    fourier 1 (x + y) = fourier 1 x * fourier 1 y := by
  rw [fourier_one, fourier_one, fourier_one, toCircle_add, Circle.coe_mul]

private lemma norm_one_sub_circle_fourier_le_half_turn {t : ℝ} (ht : |t| ≤ 1 / 2) :
    4 * |t| ≤ ‖1 - fourier 1 (t : AddCircle (1 : ℝ))‖ := by
  have hExp : fourier 1 (t : AddCircle (1 : ℝ)) =
      Complex.exp (I * ((2 * Real.pi * t : ℝ) : ℂ)) := by
    rw [fourier_coe_apply]
    congr 1
    push_cast
    ring
  have hLow := Real.le_sin_mul (x := 2 * |t|) (by positivity) (by linarith only [ht])
  have hArg : Real.pi / 2 * (2 * |t|) = Real.pi * |t| := by ring
  rw [hArg] at hLow
  have hAbs : |Real.sin (Real.pi * t)| = |Real.sin (Real.pi * |t|)| := by
    rcases le_total 0 t with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, mul_neg, Real.sin_neg, abs_neg]
  rw [norm_sub_rev, hExp, Complex.norm_exp_I_mul_ofReal_sub_one,
    show 2 * Real.pi * t / 2 = Real.pi * t by ring,
    Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), hAbs]
  linarith only [hLow, le_abs_self (Real.sin (Real.pi * |t|))]

/-- The actual exterior direction has a specified angular junction and the physical
chord bound holds in the original normalized angular chart around it. -/
theorem exists_kapaev_airyleft_matching_circle_angular_junction {ε : ℝ} (hε : ε ^ 2 = 1) :
    ∃ θ₀ : AddCircle (1 : ℝ), fourier 1 θ₀ = kapaevAiryLeftHalfDirection ε ^ 2 ∧
      ∀ a ρ r t : ℝ, 0 < a → 0 ≤ ρ → ρ ≤ r → |t| ≤ 1 / 2 →
        a / 2 * (r - ρ + 4 * ρ * |t|) ≤
          ‖kapaevAiryScaledLeftRay a ε r -
            kapaevMatchingCircle a (a * ρ) (θ₀ + (t : AddCircle (1 : ℝ)))‖ := by
  let v := kapaevAiryLeftHalfDirection ε ^ 2
  have hv : ‖v‖ = 1 := norm_kapaevAiryLeftRay_tangent hε
  let vCircle : Circle := ⟨v, mem_sphere_zero_iff_norm.mpr hv⟩
  let H := AddCircle.homeomorphCircle (T := (1 : ℝ)) (by norm_num : (1 : ℝ) ≠ 0)
  let θ₀ := H.symm vCircle
  have hθ : fourier 1 θ₀ = v := by
    rw [fourier_one, ← AddCircle.homeomorphCircle_apply (by norm_num : (1 : ℝ) ≠ 0)]
    change ((H θ₀ : Circle) : ℂ) = v
    rw [show H θ₀ = vCircle from H.apply_symm_apply vCircle]
  refine ⟨θ₀, hθ, ?_⟩
  intro a ρ r t ha hρ hr ht
  have hChord := kapaev_airyleft_matching_circle_junction_distance ha hε hρ hr
    (θ₀ + (t : AddCircle (1 : ℝ)))
  have hNorm : ‖v - fourier 1 (θ₀ + (t : AddCircle (1 : ℝ)))‖ =
      ‖1 - fourier 1 (t : AddCircle (1 : ℝ))‖ := by
    rw [circleFourier_one_add, hθ, ← mul_one_sub, norm_mul, hv, one_mul]
  change a / 2 * (r - ρ + ρ * ‖v - fourier 1 (θ₀ + (t : AddCircle (1 : ℝ)))‖) ≤ _ at hChord
  rw [hNorm] at hChord
  have hd := mul_le_mul_of_nonneg_left (norm_one_sub_circle_fourier_le_half_turn ht) hρ
  have h' : r - ρ + 4 * ρ * |t| ≤ r - ρ + ρ * ‖1 - fourier 1 (t : AddCircle (1 : ℝ))‖ := by
    linarith only [hd]
  exact (mul_le_mul_of_nonneg_left h' (by positivity)).trans hChord

/-- The normalized circle angle at the point where the original exterior ray exits. -/
def kapaevExteriorJunctionAngle {ε : ℝ} (hε : ε ^ 2 = 1) : AddCircle (1 : ℝ) :=
  (exists_kapaev_airyleft_matching_circle_angular_junction hε).choose

/-- The angular parametrization of either half of the actual matching circle. -/
def kapaevExteriorJunctionHalfAngle {ε : ℝ} (hε : ε ^ 2 = 1) (σ t : ℝ) : AddCircle (1 : ℝ) :=
  kapaevExteriorJunctionAngle hε + ((σ * t : ℝ) : AddCircle (1 : ℝ))

lemma continuous_kapaevExteriorJunctionHalfAngle {ε : ℝ} (hε : ε ^ 2 = 1) (σ : ℝ) :
    Continuous (kapaevExteriorJunctionHalfAngle hε σ) :=
  by
    unfold kapaevExteriorJunctionHalfAngle
    exact continuous_const.add
      ((AddCircle.continuous_mk' (1 : ℝ)).comp
        (continuous_const.mul continuous_id))

/-- Both original Cauchy cross kernels obey inverse-sum bounds in either angular half. The
ray variable `s` is the excess normalized physical radius beyond the matching circle. -/
theorem norm_kapaev_circle_exterior_cross_kernels_le {a ε ρ σ s t : ℝ} (ha : 0 < a)
    (hε : ε ^ 2 = 1) (hρ : 0 < ρ) (hσ : |σ| = 1) (hs : 0 < s)
    (ht : t ∈ Ioc (0 : ℝ) (1 / 2)) :
    let θ := kapaevExteriorJunctionHalfAngle hε σ t
    let C := kapaevMatchingCircle a (a * ρ) θ
    let Q := kapaevAiryScaledLeftRay a ε (ρ + s)
    let m := min 1 (4 * ρ)
    ‖(((a * ρ : ℝ) : ℂ) * fourier 1 θ) / (C - Q)‖ ≤ (2 * ρ / m) / (s + t) ∧
      ‖((a : ℂ) * kapaevAiryLeftHalfDirection ε ^ 2) / (Q - C)‖ ≤ (2 / m) / (s + t) := by
  dsimp only
  let θ := kapaevExteriorJunctionHalfAngle hε σ t
  let C := kapaevMatchingCircle a (a * ρ) θ
  let Q := kapaevAiryScaledLeftRay a ε (ρ + s)
  let m := min 1 (4 * ρ)
  have ht₀ : 0 < t := ht.1
  have hAbs : |σ * t| = t := by rw [abs_mul, hσ, abs_of_pos ht₀, one_mul]
  have hm : 0 < m := lt_min (by norm_num) (by positivity)
  have hd := (exists_kapaev_airyleft_matching_circle_angular_junction hε).choose_spec.2
    a ρ (ρ + s) (σ * t) ha hρ.le (le_add_of_nonneg_right hs.le) (by rw [hAbs]; exact ht.2)
  rw [hAbs, add_sub_cancel_left] at hd
  have hMin : m * (s + t) ≤ s + 4 * ρ * t := by
    rw [mul_add]
    exact add_le_add (by simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (min_le_left (1 : ℝ) (4 * ρ)) hs.le)
      (mul_le_mul_of_nonneg_right (min_le_right (1 : ℝ) (4 * ρ)) ht₀.le)
  have hd' : (a / 2) * m * (s + t) ≤ ‖Q - C‖ := by
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left hMin (by positivity)).trans hd
  have hPos : 0 < a / 2 * m * (s + t) := by positivity
  have hAngular : ‖fourier 1 θ‖ = 1 := by rw [fourier_apply, Circle.norm_coe]
  change ‖(((a * ρ : ℝ) : ℂ) * fourier 1 θ) / (C - Q)‖ ≤ (2 * ρ / m) / (s + t) ∧
    ‖((a : ℂ) * kapaevAiryLeftHalfDirection ε ^ 2) / (Q - C)‖ ≤ (2 / m) / (s + t)
  constructor
  · rw [norm_div, norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos (mul_pos ha hρ),
      hAngular, mul_one, norm_sub_rev]
    calc
      _ ≤ (a * ρ) / (a / 2 * m * (s + t)) :=
        div_le_div_of_nonneg_left (by positivity) hPos hd'
      _ = _ := by field_simp [ha.ne', hm.ne', (add_pos hs ht₀).ne']
  · rw [norm_div, norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos ha,
      norm_kapaevAiryLeftRay_tangent hε, mul_one]
    calc
      _ ≤ a / (a / 2 * m * (s + t)) := div_le_div_of_nonneg_left ha.le hPos hd'
      _ = _ := by field_simp [ha.ne', hm.ne', (add_pos hs ht₀).ne']

end WP.Analysis.PainleveKapaevSaddleActual
