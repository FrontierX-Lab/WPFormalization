import Papers.WP.Proof.Geometry.ActualCuspDisk.Planar
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! The fixed cusp disk excursion replacement in Appendix N.2. Length
uses the actual disk factor in the filled complex coordinate. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
open Set MeasureTheory
open scoped ENNReal Interval

namespace WP.V5.Spectral.CuspDisk

/-- Length of a path in the literal filled disk coordinate. -/
def diskCurveLength (b : ℝ) (γ : ℝ → ℂ) : ℝ≥0∞ :=
  ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (Real.sqrt (diskFactor b (γ t)) * ‖deriv γ t‖)

/-- Intrinsic distance when the path must stay in the fixed disk. -/
def diskIntrinsicEDist (b : ℝ) (p q : ℂ) : ℝ≥0∞ :=
  ⨅ γ : ℝ → ℂ, ⨅ (_ : ContDiff ℝ 1 γ), ⨅ (_ : γ 0 = p), ⨅ (_ : γ 1 = q),
    ⨅ (_ : ∀ t ∈ Icc (0 : ℝ) 1, ‖γ t‖ ≤ 1), diskCurveLength b γ

private theorem norm_exp_angle_sub_one (θ : ℝ) :
    ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ = 2 * |Real.sin (θ / 2)| := by
  have hsq : ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ^ 2 = (2 * |Real.sin (θ / 2)|) ^ 2 := by
    rw [Complex.sq_norm, Complex.exp_mul_I]
    simp only [Complex.cos_ofReal_re, Complex.cos_ofReal_im, Complex.sin_ofReal_re,
      Complex.sin_ofReal_im, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re,
      Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.one_re, Complex.one_im, mul_zero, mul_one, sub_zero, add_zero, zero_add,
      mul_pow, sq_abs]
    have hCos := Real.cos_two_mul (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at hCos
    nlinarith [Real.sin_sq_add_cos_sq θ, Real.sin_sq_add_cos_sq (θ / 2)]
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq

theorem angle_le_euclidean_chord (θ : ℝ) (hθ : |θ| ≤ Real.pi) :
    |θ| ≤ Real.pi / 2 * ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ := by
  have hSin : Real.sin (|θ| / 2) = |Real.sin (θ / 2)| := by
    rcases le_total 0 θ with h | h
    · rw [abs_of_nonneg h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi
        (by positivity) (by rw [abs_of_nonneg h] at hθ; linarith))]
    · rw [abs_of_nonpos h, neg_div, Real.sin_neg,
        abs_of_nonpos (by
          have hn := Real.sin_nonneg_of_nonneg_of_le_pi
            (x := -(θ / 2)) (by linarith) (by rw [abs_of_nonpos h] at hθ; linarith)
          rwa [Real.sin_neg, neg_nonneg] at hn)]
  rw [norm_exp_angle_sub_one, ← hSin]
  have h := Real.mul_le_sin (x := |θ| / 2) (by positivity) (by linarith)
  have hp : 0 < Real.pi := Real.pi_pos
  have hLinear : |θ| / Real.pi ≤ Real.sin (|θ| / 2) := by
    convert h using 1
    ring
  rw [div_le_iff₀ Real.pi_pos] at hLinear
  linarith

private theorem euclidean_chord_le_diskCurveLength {b m : ℝ} (hm : 0 < m)
    (hLower : ∀ z : ℂ, ‖z‖ ≤ 1 → m ≤ diskFactor b z)
    {γ : ℝ → ℂ} (hγ : ContDiff ℝ 1 γ) (hDisk : ∀ t ∈ Icc (0 : ℝ) 1, ‖γ t‖ ≤ 1) :
    ENNReal.ofReal (Real.sqrt m * ‖γ 1 - γ 0‖) ≤ diskCurveLength b γ := by
  have hCont := hγ.continuous_deriv_one
  have hi : IntervalIntegrable (deriv γ) volume 0 1 := hCont.intervalIntegrable _ _
  have hFT := intervalIntegral.integral_deriv_eq_sub (f := γ) (a := 0) (b := 1)
    (fun t _ => (hγ.differentiable (by norm_num)) t) hi
  have hChord := intervalIntegral.norm_integral_le_integral_norm
    (f := deriv γ) (μ := volume) (show (0 : ℝ) ≤ 1 by norm_num)
  rw [hFT] at hChord
  have hInt : IntegrableOn (fun t => Real.sqrt m * ‖deriv γ t‖) (Ioc (0 : ℝ) 1) :=
    (continuous_const.mul hCont.norm).intervalIntegrable 0 1 |>.1
  calc
    _ ≤ ENNReal.ofReal (Real.sqrt m * ∫ t in (0 : ℝ)..1, ‖deriv γ t‖) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hChord (Real.sqrt_nonneg _))
    _ = ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (Real.sqrt m * ‖deriv γ t‖) := by
      rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le zero_le_one]
      exact ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all _ fun _ => by positivity)
    _ ≤ diskCurveLength b γ := by
      apply setLIntegral_mono' measurableSet_Ioc
      intro t ht
      exact ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right
          (Real.sqrt_le_sqrt (hLower _ (hDisk t (Ioc_subset_Icc_self ht)))) (norm_nonneg _))

/-- The explicit unit-circle boundary arc, measured with the actual
cusp factor, is bounded by its Euclidean chord times the uniform speed bound. -/
theorem fixed_disk_boundary_arc_length_le_chord (b M : ℝ)
    (hUpper : ∀ z : ℂ, ‖z‖ ≤ 1 → diskFactor b z ≤ M)
    (p q : ℂ) (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) :
    ∃ γ : ℝ → ℂ, ContDiff ℝ 1 γ ∧ γ 0 = p ∧ γ 1 = q ∧ (∀ t, ‖γ t‖ = 1) ∧
      diskCurveLength b γ ≤ ENNReal.ofReal (Real.sqrt M * (Real.pi / 2) * ‖q - p‖) := by
  have hp0 : p ≠ 0 := norm_ne_zero_iff.mp (by rw [hp]; norm_num)
  let θ := (q / p).arg
  have hθ : |θ| ≤ Real.pi := Complex.abs_arg_le_pi _
  have hPhase : Complex.exp ((θ : ℂ) * Complex.I) = q / p := by
    rw [Complex.exp_mul_I]
    have h := Complex.norm_mul_cos_add_sin_mul_I (q / p)
    rw [norm_div, hp, hq, div_one, Complex.ofReal_one, one_mul] at h
    exact h
  let γ : ℝ → ℂ := fun t => p * Complex.exp ((↑(t * θ) : ℂ) * Complex.I)
  have hγ : ContDiff ℝ 1 γ := by
    have hReal : ContDiff ℝ 1 (fun t : ℝ => t * θ) := contDiff_id.mul contDiff_const
    exact contDiff_const.mul (((Complex.ofRealCLM.contDiff.comp hReal).mul contDiff_const).cexp)
  have hγ0 : γ 0 = p := by simp [γ]
  have hγ1 : γ 1 = q := by
    simp only [γ, one_mul, hPhase]
    rw [div_eq_mul_inv]
    calc
      p * (q * p⁻¹) = q * (p * p⁻¹) := by ring
      _ = q := by rw [mul_inv_cancel₀ hp0, mul_one]
  have hCircle (t : ℝ) : ‖γ t‖ = 1 := by
    simp [γ, hp, Complex.norm_exp, Complex.mul_re]
  have hDeriv (t : ℝ) : ‖deriv γ t‖ = |θ| := by
    have hD := ((hasDerivAt_id t).mul_const θ).ofReal_comp.mul_const Complex.I
    have hG := hD.cexp.const_mul p
    rw [show deriv γ t = _ from hG.deriv]
    simp [hp, Complex.norm_exp, Complex.mul_re]
  have hChord : |θ| ≤ Real.pi / 2 * ‖q - p‖ := by
    have h := angle_le_euclidean_chord θ hθ
    rw [hPhase] at h
    have he : q / p - 1 = (q - p) / p := by rw [sub_div,div_self hp0]
    rwa [he,norm_div,hp,div_one] at h
  have hLength : diskCurveLength b γ ≤ ENNReal.ofReal (Real.sqrt M * |θ|) := by
    calc
      _ ≤ ∫⁻ _ in Ioc (0 : ℝ) 1, ENNReal.ofReal (Real.sqrt M * |θ|) := by
        apply setLIntegral_mono' measurableSet_Ioc
        intro t _
        rw [hDeriv]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
          (Real.sqrt_le_sqrt (hUpper (γ t) (hCircle t).le)) (abs_nonneg _))
      _ = _ := by simp [lintegral_const, Real.volume_Ioc]
  refine ⟨γ, hγ, hγ0, hγ1, hCircle, hLength.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hChord (Real.sqrt_nonneg _)

/-- In the genuine fixed cusp cap, every pair of boundary points admits
a boundary arc of length at most a fixed multiple of its intrinsic disk
distance. The constant is independent of the ambient cusp and surface. -/
theorem fixed_disk_boundary_arc_length_le_intrinsic {b : ℝ} (hb : 0 < b) :
    ∃ C : ℝ, 0 < C ∧ ∀ p q : ℂ, ‖p‖ = 1 → ‖q‖ = 1 →
      ∃ γ : ℝ → ℂ, ContDiff ℝ 1 γ ∧ γ 0 = p ∧ γ 1 = q ∧ (∀ t, ‖γ t‖ = 1) ∧
        diskCurveLength b γ ≤ ENNReal.ofReal C * diskIntrinsicEDist b p q := by
  obtain ⟨m, M, hm, hM, hBounds⟩ := fixed_disk_uniform_bounds hb
  let C := Real.sqrt M * (Real.pi / 2) / Real.sqrt m
  refine ⟨C, by positivity, ?_⟩
  intro p q hp hq
  obtain ⟨γ, hγ, hγ0, hγ1, hCircle, hLength⟩ :=
    fixed_disk_boundary_arc_length_le_chord b M (fun z hz => (hBounds z hz).2) p q hp hq
  have hDist : ENNReal.ofReal (Real.sqrt m * ‖q - p‖) ≤ diskIntrinsicEDist b p q := by
    simp only [diskIntrinsicEDist, le_iInf_iff]
    intro f hf hfp hfq hDisk
    simpa only [hfp,hfq] using euclidean_chord_le_diskCurveLength hm
      (fun z hz => (hBounds z hz).1) hf hDisk
  refine ⟨γ, hγ, hγ0, hγ1, hCircle, hLength.trans ?_⟩
  calc
    _ = ENNReal.ofReal C * ENNReal.ofReal (Real.sqrt m * ‖q - p‖) := by
      rw [← ENNReal.ofReal_mul (show 0 ≤ C by positivity)]
      congr 1
      dsimp [C]
      field_simp [(Real.sqrt_pos.2 hm).ne']
    _ ≤ _ := by gcongr

end WP.V5.Spectral.CuspDisk
