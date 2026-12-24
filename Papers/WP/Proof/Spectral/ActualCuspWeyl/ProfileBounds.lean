import Papers.WP.Proof.Spectral.ActualCuspWeyl.ProfileMass
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-! Bounds for a compact oscillatory envelope and its scaled differential residual. -/

noncomputable section
set_option autoImplicit false
open Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal Topology

namespace WP.Analysis

/-- A fixed cutoff with positive finite mass on the actual log-height line. -/
theorem exists_cuspWeylEnvelope :
    ∃ χ : ℝ → ℂ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ Icc (-1 : ℝ) 1 ∧
      0 < (∫⁻ t : ℝ, ENNReal.ofReal (‖χ t‖ ^ 2)) ∧
      (∫⁻ t : ℝ, ENNReal.ofReal (‖χ t‖ ^ 2)) ≠ ⊤ := by
  let b : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let χ (t : ℝ) : ℂ := b t
  have hχ : ContDiff ℝ ∞ χ := Complex.ofRealCLM.contDiff.comp b.contDiff
  have hSupport : Function.support χ = Function.support (b : ℝ → ℝ) := by
    ext t
    simp only [Function.mem_support, χ, Complex.ofReal_ne_zero]
  have hTs : tsupport χ = closedBall (0 : ℝ) 1 := by
    change closure (Function.support χ) = _
    rw [hSupport]
    exact b.tsupport_eq
  have hS : HasCompactSupport χ := by rw [HasCompactSupport, hTs]; exact isCompact_closedBall _ _
  have hSub : tsupport χ ⊆ Icc (-1 : ℝ) 1 := by
    rw [hTs]
    intro t ht
    rw [mem_closedBall, dist_zero_right, Real.norm_eq_abs] at ht
    exact abs_le.mp ht
  have hM : MemLp χ 2 (volume : Measure ℝ) := hχ.continuous.memLp_of_hasCompactSupport hS
  have hLp : (∫⁻ t : ℝ, ENNReal.ofReal (‖χ t‖ ^ 2)) ≠ ⊤ := by
    have h := eLpNorm_nnreal_pow_eq_lintegral (p := (2 : NNReal)) (f := χ)
      (by norm_num) hM.aestronglyMeasurable
    have he : (∫⁻ t : ℝ, ENNReal.ofReal (‖χ t‖ ^ 2)) = eLpNorm χ 2 volume ^ 2 := by
      simpa [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm] using h.symm
    rw [he]
    exact ENNReal.pow_ne_top hM.eLpNorm_ne_top
  have hB : ∀ t ∈ Icc (-(1 / 2) : ℝ) (1 / 2), χ t = 1 := by
    intro t ht
    have hh : t ∈ closedBall (0 : ℝ) b.rIn := by
      rw [mem_closedBall, dist_zero_right, Real.norm_eq_abs]
      exact abs_le.mpr ht
    change ((b t : ℝ) : ℂ) = 1
    rw [b.one_of_mem_closedBall hh, Complex.ofReal_one]
  have hMass : (1 : ℝ≥0∞) ≤ ∫⁻ t : ℝ, ENNReal.ofReal (‖χ t‖ ^ 2) := by
    calc
      (1 : ℝ≥0∞) = ∫⁻ _ in Icc (-(1 / 2) : ℝ) (1 / 2), (1 : ℝ≥0∞) := by
        rw [lintegral_const, Measure.restrict_apply_univ, one_mul, Real.volume_Icc]
        norm_num
      _ ≤ _ := by
        rw [← lintegral_indicator measurableSet_Icc]
        apply lintegral_mono
        intro t
        by_cases ht : t ∈ Icc (-(1 / 2) : ℝ) (1 / 2)
        · rw [indicator_of_mem ht]
          change 1 ≤ ENNReal.ofReal (‖χ t‖ ^ 2)
          rw [hB t ht]
          simp
        · rw [indicator_of_notMem ht]
          exact zero_le
  exact ⟨χ, hχ, hS, hSub, zero_lt_one.trans_le hMass, hLp⟩

/-- The exact residual of the flat oscillation at frequency `k`. -/
def cuspWeylResidual (χ : ℝ → ℂ) (k c L t : ℝ) : ℂ :=
  -iteratedDeriv 2 (cuspWeylProfile χ k c L) t - (k ^ 2 : ℝ) • cuspWeylProfile χ k c L t

/-- The scaled residual is (O(L^{-1})) uniformly at every log height. -/
theorem norm_cuspWeylResidual_le (χ : ℝ → ℂ) (hχ : ContDiff ℝ 2 χ)
    (k c L t M₁ M₂ : ℝ) (hL : 1 ≤ L) (_hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hBound₁ : ∀ z, ‖deriv χ z‖ ≤ M₁) (hBound₂ : ∀ z, ‖iteratedDeriv 2 χ z‖ ≤ M₂) :
    ‖cuspWeylResidual χ k c L t‖ ≤ (M₂ + 2 * |k| * M₁) / L := by
  let a := Complex.I * (k : ℂ)
  let d : ℂ := (L⁻¹ : ℝ)
  let z := (t - c) / L
  have hD : ‖d‖ = L⁻¹ := by
    change ‖((L⁻¹ : ℝ) : ℂ)‖ = _
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (zero_le_one.trans hL))]
  have hA : ‖a‖ = |k| := by simp [a, Complex.norm_real, Real.norm_eq_abs]
  have hTwo : ‖(2 : ℂ)‖ = 2 := by norm_num
  have hW : ‖Complex.exp (a * (t : ℂ))‖ = 1 := by
    rw [Complex.norm_exp]
    simp [a, Complex.mul_re]
  have hInv : 0 ≤ L⁻¹ := inv_nonneg.mpr (zero_le_one.trans hL)
  have hInv1 : L⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hL
  have hInvSq : L⁻¹ ^ 2 ≤ L⁻¹ := by
    simpa only [pow_two, mul_one] using mul_le_mul_of_nonneg_left hInv1 hInv
  have hEq : cuspWeylResidual χ k c L t =
      -(d ^ 2 * iteratedDeriv 2 χ z + 2 * a * d * deriv χ z) * Complex.exp (a * (t : ℂ)) :=
    iteratedDeriv_cuspWeylProfile_residual χ hχ k c L t
  rw [hEq, norm_mul, hW, mul_one, norm_neg]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_pow, hD, norm_mul, norm_mul, norm_mul, hTwo, hA, hD]
  have h1 := mul_le_mul_of_nonneg_left (hBound₁ z)
    (show 0 ≤ 2 * |k| * L⁻¹ by positivity)
  have h2 := mul_le_mul_of_nonneg_left (hBound₂ z) (sq_nonneg L⁻¹)
  have h3 := mul_le_mul_of_nonneg_right hInvSq hM₂
  rw [div_eq_mul_inv]
  nlinarith only [h1, h2, h3]

theorem support_cuspWeylResidual_subset (χ : ℝ → ℂ) (hχ : tsupport χ ⊆ Icc (-1 : ℝ) 1)
    (k c L : ℝ) (hL : 0 < L) :
    Function.support (cuspWeylResidual χ k c L) ⊆ Icc (c - L) (c + L) := by
  intro t ht
  by_contra hOut
  let f := cuspWeylProfile χ k c L
  have hNo : t ∉ tsupport f := fun h => hOut (tsupport_cuspWeylProfile_subset χ hχ k c L hL h)
  have hNear : ∀ᶠ y in 𝓝 t, y ∉ tsupport f := isClosed_closure.isOpen_compl.mem_nhds hNo
  have hZ : f =ᶠ[𝓝 t] fun _ => 0 :=
    hNear.mono fun _ hn => notMem_support.mp (fun h => hn (subset_closure h))
  have hP := hZ.self_of_nhds
  have hQ := hZ.deriv.deriv_eq
  have hV : cuspWeylResidual χ k c L t = 0 := by
    change -iteratedDeriv 2 f t - (k ^ 2 : ℝ) • f t = _
    rw [show 2 = 1 + 1 by decide, iteratedDeriv_succ', iteratedDeriv_one, hQ, hP]
    simp
  exact ht hV

/-- The residual mass is bounded by the pointwise residual squared times
the exact length of its logarithmic support interval. -/
theorem lintegral_norm_sq_cuspWeylResidual_le (χ : ℝ → ℂ) (hχ : ContDiff ℝ 2 χ)
    (hSupport : tsupport χ ⊆ Icc (-1 : ℝ) 1) (k c L M₁ M₂ : ℝ)
    (hL : 1 ≤ L) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hBound₁ : ∀ z, ‖deriv χ z‖ ≤ M₁) (hBound₂ : ∀ z, ‖iteratedDeriv 2 χ z‖ ≤ M₂) :
    (∫⁻ t : ℝ, ENNReal.ofReal (‖cuspWeylResidual χ k c L t‖ ^ 2)) ≤
      ENNReal.ofReal (2 * (M₂ + 2 * |k| * M₁) ^ 2 / L) := by
  let S := Icc (c - L) (c + L)
  let Q := M₂ + 2 * |k| * M₁
  let F (t : ℝ) := ENNReal.ofReal (‖cuspWeylResidual χ k c L t‖ ^ 2)
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hS : MeasurableSet S := measurableSet_Icc
  have hSub := support_cuspWeylResidual_subset χ hSupport k c L hLp
  calc
    ∫⁻ t, F t = ∫⁻ t in S, F t := by
      rw [← lintegral_indicator hS]
      apply lintegral_congr
      intro t
      by_cases ht : t ∈ S
      · rw [indicator_of_mem ht]
      · have hZero := notMem_support.mp (fun h => ht (hSub h))
        rw [indicator_of_notMem ht]
        simp [F, hZero]
    _ ≤ ∫⁻ _ in S, ENNReal.ofReal ((Q / L) ^ 2) := by
      apply lintegral_mono
      intro t
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _)
        (norm_cuspWeylResidual_le χ hχ k c L t M₁ M₂ hL hM₁ hM₂ hBound₁ hBound₂) 2)
    _ = _ := by
      rw [lintegral_const, Measure.restrict_apply_univ, show volume S = ENNReal.ofReal (2 * L) by
        unfold S
        rw [Real.volume_Icc]
        congr 1
        ring, ← ENNReal.ofReal_mul (sq_nonneg _)]
      congr 1
      (field_simp [hLp.ne']; ring)

end WP.Analysis
