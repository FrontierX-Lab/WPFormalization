import Papers.WP.Proof.RandomGeometry.V5BCNative.LegacyBase.BCCoefficientMeasures
import Papers.WP.Proof.Analysis.BesselDictionary

noncomputable section

open MeasureTheory Set

namespace WP.V5.BC

/-- BC's critical value of its tree series Z; the paper's actual first J0 zero is retained. -/
def criticalZ : ℝ := y₀ / Real.pi ^ 2

def criticalXi : ℝ := xCritical / Real.pi ^ 2

/-- Entire expressions, including the removable value at type zero. -/
def criticalH (θ : ℝ) : ℝ := a (θ ^ 2 * criticalZ)

def criticalF (θ : ℝ) : ℝ :=
  -criticalZ * (iteratedDeriv 2 X ((θ ^ 2 * criticalZ : ℝ) : ℂ)).re

theorem criticalZ_pos : 0 < criticalZ := div_pos y₀_pos (sq_pos_of_pos Real.pi_pos)

theorem criticalZ_eq_firstJ0 : criticalZ = (firstJ₀Zero / (2 * Real.pi)) ^ 2 := by
  rw [criticalZ, y₀_eq_firstJ0Zero]
  field_simp
  ring

theorem criticalArgument (θ : ℝ) (hθ : θ ∈ Icc 0 Real.pi) :
    θ ^ 2 * criticalZ ∈ Icc 0 y₀ := by
  have heq : θ ^ 2 * criticalZ = (θ / Real.pi) ^ 2 * y₀ := by
    rw [criticalZ]
    field_simp
  have hq0 : 0 ≤ θ / Real.pi := div_nonneg hθ.1 Real.pi_pos.le
  have hq1 : θ / Real.pi ≤ 1 := (div_le_one Real.pi_pos).mpr hθ.2
  rw [heq]
  constructor
  · exact mul_nonneg (sq_nonneg _) y₀_pos.le
  · have hq2 : (θ / Real.pi) ^ 2 ≤ 1 := by
      simpa only [one_pow] using (sq_le_sq₀ hq0 (by norm_num : (0 : ℝ) ≤ 1)).mpr hq1
    exact (mul_le_mul_of_nonneg_right hq2 y₀_pos.le).trans_eq (one_mul _)

theorem criticalArgument_lt (θ : ℝ) (hθ : θ ∈ Ico 0 Real.pi) :
    θ ^ 2 * criticalZ ∈ Ico 0 y₀ := by
  have harg := criticalArgument θ ⟨hθ.1, hθ.2.le⟩
  have hsquare : θ ^ 2 < Real.pi ^ 2 := (sq_lt_sq₀ hθ.1 Real.pi_pos.le).mpr hθ.2
  refine ⟨harg.1, ?_⟩
  have hid : Real.pi ^ 2 * criticalZ = y₀ := by
    rw [criticalZ]
    field_simp
  exact (mul_lt_mul_of_pos_right hsquare criticalZ_pos).trans_eq hid

theorem criticalH_pos (θ : ℝ) (hθ : θ ∈ Ico 0 Real.pi) : 0 < criticalH θ :=
  a_pos _ (criticalArgument_lt θ hθ)

theorem criticalF_pos (θ : ℝ) (hθ : θ ∈ Icc 0 Real.pi) : 0 < criticalF θ := by
  have harg := criticalArgument θ hθ
  have hn : (iteratedDeriv 2 X ((θ ^ 2 * criticalZ : ℝ) : ℂ)).re < 0 :=
    second_X_neg_interval _ ⟨harg.1, by linarith [harg.2, y₀_lt_three_halves]⟩
  exact mul_pos_of_neg_of_neg (neg_neg_of_pos criticalZ_pos) hn

theorem criticalXi_pos : 0 < criticalXi := by
  apply div_pos _ (sq_pos_of_pos Real.pi_pos)
  exact XR_pos_interval y₀ ⟨y₀_pos, by linarith [y₀_lt_three_halves]⟩

theorem continuous_criticalH : Continuous criticalH := by
  have ha : Continuous a := by
    unfold a
    simpa only [iteratedDeriv_one, Function.comp_def] using Complex.continuous_re.comp
      ((iteratedDeriv_X_differentiable 1).continuous.comp Complex.continuous_ofReal)
  exact ha.comp (by fun_prop)

theorem continuous_criticalF : Continuous criticalF := by
  have hh := (iteratedDeriv_X_differentiable 2).continuous
  exact continuous_const.mul (Complex.continuous_re.comp (hh.comp (by fun_prop)))

theorem criticalH_eq_J0 (θ : ℝ) :
    criticalH θ = (besselJ₀ (((firstJ₀Zero * θ / Real.pi : ℝ) : ℂ))).re := by
  rw [criticalH, a, besselJ0_eq_derivX_square]
  have heq : θ ^ 2 * criticalZ = (firstJ₀Zero * θ / Real.pi) ^ 2 / 4 := by
    rw [criticalZ, y₀_eq_firstJ0Zero]
    field_simp
  apply congrArg (fun z : ℂ ↦ (deriv X z).re)
  exact_mod_cast heq

theorem criticalF_eq_XR_div (θ : ℝ) (hθ : θ ≠ 0) :
    criticalF θ = XR (θ ^ 2 * criticalZ) / θ ^ 2 := by
  rw [XR_eq_neg_mul_second]
  unfold criticalF
  field_simp

theorem criticalH_zero : criticalH 0 = 1 := by simp [criticalH, a_zero]

theorem criticalH_pi : criticalH Real.pi = 0 := by
  have heq : Real.pi ^ 2 * criticalZ = y₀ := by rw [criticalZ]; field_simp
  rw [criticalH, heq, a_y₀_zero]

theorem criticalF_zero : criticalF 0 = criticalZ := by
  have hd : iteratedDeriv 2 X (0 : ℂ) = -1 := by
    simpa using iteratedDeriv_X_succ_zero 1
  norm_num [criticalF, hd]

theorem criticalF_pi : criticalF Real.pi = criticalXi := by
  have heq : Real.pi ^ 2 * criticalZ = y₀ := by rw [criticalZ]; field_simp
  rw [criticalF_eq_XR_div _ Real.pi_ne_zero, heq]
  rfl

/-- Actual series identity; no square-root branch choice is introduced. -/
theorem X_square_eq_mul_J1 (z : ℂ) : X (z ^ 2) = z * besselJ₁ (2 * z) := by
  unfold X besselJ₁
  rw [← tsum_mul_left]
  apply tsum_congr
  intro n
  simp only [mul_div_cancel_left₀ _ (by norm_num : (2 : ℂ) ≠ 0)]
  have hp : z * z ^ (2 * n + 1) = (z ^ 2) ^ (n + 1) := by
    rw [← pow_mul, ← pow_succ']
    congr 1
  rw [← hp]
  ring

/-- The BC critical series is literally the original J1 expression away from zero. -/
theorem criticalF_eq_J1 (θ : ℝ) (hθ : θ ≠ 0) :
    criticalF θ = firstJ₀Zero / (2 * Real.pi * θ) *
      (besselJ₁ (((firstJ₀Zero * θ / Real.pi : ℝ) : ℂ))).re := by
  let q : ℝ := firstJ₀Zero * θ / (2 * Real.pi)
  have hq : q ^ 2 = θ ^ 2 * criticalZ := by
    rw [criticalZ_eq_firstJ0]
    dsimp only [q]
    field_simp
  have hqC : (q : ℂ) ^ 2 = ((θ ^ 2 * criticalZ : ℝ) : ℂ) := by exact_mod_cast hq
  have htwo : (2 : ℂ) * (q : ℂ) = (((firstJ₀Zero * θ / Real.pi : ℝ) : ℂ)) := by
    dsimp only [q]
    push_cast
    field_simp
  have hX := X_square_eq_mul_J1 (q : ℂ)
  rw [hqC, htwo] at hX
  have hXR : XR (θ ^ 2 * criticalZ) = q *
      (besselJ₁ (((firstJ₀Zero * θ / Real.pi : ℝ) : ℂ))).re := by
    simpa only [XR, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero] using congrArg Complex.re hX
  rw [criticalF_eq_XR_div θ hθ, hXR]
  dsimp only [q]
  field_simp

theorem criticalXi_eq_J1 : criticalXi = firstJ₀Zero / (2 * Real.pi ^ 2) *
    (besselJ₁ (firstJ₀Zero : ℂ)).re := by
  rw [← criticalF_pi, criticalF_eq_J1 _ Real.pi_ne_zero,
    mul_div_cancel_right₀ _ Real.pi_ne_zero]
  congr 1
  ring

end WP.V5.BC
