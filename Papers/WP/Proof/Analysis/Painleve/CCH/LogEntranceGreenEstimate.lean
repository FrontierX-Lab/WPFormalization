import Papers.WP.Proof.Analysis.Painleve.CCH.LogEntranceProfileGeometry
import Mathlib.Analysis.Calculus.MeanValue

/-! Exact saddle propagation and a variable-profile nonlinear fencing
estimate. These are ordinary finite-interval ODE results, not assumed
tracking data for the actual PI solution. -/
noncomputable section
namespace WP.Analysis.PainleveLogEntrance
open Set Filter Complex MeasureTheory
open scoped Topology

def saddleSemigroup (t : ℝ) (v : Fin 2 → ℂ) : Fin 2 → ℂ :=
  ![exp (-(t : ℂ)) * v 0, exp (t : ℂ) * v 1]

lemma saddleSemigroup_zero (v : Fin 2 → ℂ) : saddleSemigroup 0 v = v := by
  ext i
  fin_cases i <;> simp [saddleSemigroup]

lemma saddleSemigroup_add (s t : ℝ) (v : Fin 2 → ℂ) :
    saddleSemigroup (s + t) v = saddleSemigroup s (saddleSemigroup t v) := by
  ext i
  fin_cases i <;> simp [saddleSemigroup, Complex.exp_add, mul_assoc]
  all_goals ring

lemma saddleSemigroup_norm {t : ℝ} (ht : 0 ≤ t) (v : Fin 2 → ℂ) :
    ‖saddleSemigroup t v‖ ≤ Real.exp t * ‖v‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  fin_cases i
  · change ‖exp (-(t : ℂ)) * v 0‖ ≤ _
    rw [norm_mul, Complex.norm_exp]
    simp only [Complex.neg_re, Complex.ofReal_re]
    exact mul_le_mul (Real.exp_le_exp.mpr (show -t ≤ t by linarith))
      (norm_le_pi_norm v 0) (norm_nonneg _) (Real.exp_pos t).le
  · change ‖exp (t : ℂ) * v 1‖ ≤ _
    rw [norm_mul, Complex.norm_exp, Complex.ofReal_re]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm v 1) (Real.exp_pos t).le

/-- Exact finite Green formula; ordinary initial data and a proved ODE
produce the integral identity, with no assumed endpoint condition. -/
theorem scalar_finite_green (a : ℂ) (y f : ℝ → ℂ) {T : ℝ} (hT : 0 ≤ T)
    (hd : ∀ r ∈ Icc (0 : ℝ) T, HasDerivAt y (a * y r + f r) r)
    (hf : ContinuousOn f (Icc (0 : ℝ) T)) :
    y T = exp (a * (T : ℂ)) * y 0 +
      ∫ r : ℝ in (0 : ℝ)..T, exp (a * ((T - r : ℝ) : ℂ)) * f r := by
  let u : ℝ → ℂ := fun r => exp (-a * (r : ℂ)) * y r
  have he (r : ℝ) : HasDerivAt (fun r : ℝ => exp (-a * (r : ℂ)))
      (-a * exp (-a * (r : ℂ))) r := by
    convert (((hasDerivAt_id (r : ℂ)).const_mul (-a)).cexp).comp_ofReal using 1 <;>
      dsimp
    all_goals ring
  have hu (r : ℝ) (hr : r ∈ uIcc (0 : ℝ) T) :
      HasDerivAt u (exp (-a * (r : ℂ)) * f r) r := by
    have hr' : r ∈ Icc (0 : ℝ) T := by simpa only [uIcc_of_le hT] using hr
    convert (he r).mul (hd r hr') using 1
    ring
  have hc : ContinuousOn (fun r : ℝ => exp (-a * (r : ℂ)) * f r) (Icc 0 T) :=
    (by fun_prop : Continuous (fun r : ℝ => exp (-a * (r : ℂ)))).continuousOn.mul hf
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt hu (hc.intervalIntegrable_of_Icc hT)
  have heq : exp (a * (T : ℂ)) * exp (-a * (T : ℂ)) = 1 := by
    rw [← Complex.exp_add]
    convert Complex.exp_zero using 1
    congr 1
    ring
  have hp := congrArg (fun z : ℂ => exp (a * (T : ℂ)) * z) hi
  have hint : exp (a * (T : ℂ)) *
      (∫ r : ℝ in (0 : ℝ)..T, exp (-a * (r : ℂ)) * f r) =
        ∫ r : ℝ in (0 : ℝ)..T, exp (a * ((T - r : ℝ) : ℂ)) * f r := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro r _
    change exp (a * (T : ℂ)) * (exp (-a * (r : ℂ)) * f r) =
      exp (a * ((T - r : ℝ) : ℂ)) * f r
    rw [← mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  simp only [u, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul] at hp
  rw [hint, mul_sub, ← mul_assoc, heq, one_mul] at hp
  linear_combination -hp

def reverseErrorRHS (z m r : ℂ) (v : Fin 2 → ℂ) : Fin 2 → ℂ :=
  ![-v 1, v 1 / z - (1 + m) * v 0 - (v 0) ^ 2 / 2 + r]

def saddleCoordinates (v : Fin 2 → ℂ) : Fin 2 → ℂ :=
  ![(v 0 + v 1) / 2, (v 0 - v 1) / 2]

/-- The constant part of the actual reverse horizontal error system has
exact eigenvalues -1,+1. All profile, 1/z, nonlinear and forcing terms remain. -/
lemma reverseErrorRHS_saddle (z m r : ℂ) (v : Fin 2 → ℂ) :
    saddleCoordinates (reverseErrorRHS z m r v) =
      ![-saddleCoordinates v 0, saddleCoordinates v 1] +
        ![(v 1 / z - m * v 0 - (v 0) ^ 2 / 2 + r) / 2,
          -(v 1 / z - m * v 0 - (v 0) ^ 2 / 2 + r) / 2] := by
  ext i
  fin_cases i <;> simp [saddleCoordinates, reverseErrorRHS] <;> ring

lemma reverseErrorRHS_norm (z m r : ℂ) (v : Fin 2 → ℂ) :
    ‖reverseErrorRHS z m r v‖ ≤
      (1 + 1 / ‖z‖ + ‖m‖ + ‖v‖ / 2) * ‖v‖ + ‖r‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  have h0 := norm_le_pi_norm v 0
  have h1 := norm_le_pi_norm v 1
  fin_cases i
  · change ‖-v 1‖ ≤ _
    rw [norm_neg]
    apply h1.trans
    nlinarith [norm_nonneg v, norm_nonneg r, sq_nonneg ‖v‖,
      mul_nonneg (norm_nonneg m) (norm_nonneg v),
      mul_nonneg (one_div_nonneg.mpr (norm_nonneg z)) (norm_nonneg v)]
  · change ‖v 1 / z - (1 + m) * v 0 - (v 0) ^ 2 / 2 + r‖ ≤ _
    have hm : ‖(1 : ℂ) + m‖ ≤ 1 + ‖m‖ := by simpa using norm_add_le (1 : ℂ) m
    calc
      _ ≤ ‖v 1 / z - (1 + m) * v 0 - (v 0) ^ 2 / 2‖ + ‖r‖ := norm_add_le _ _
      _ ≤ ‖v 1 / z - (1 + m) * v 0‖ + ‖(v 0) ^ 2 / (2 : ℂ)‖ + ‖r‖ :=
        add_le_add (norm_sub_le _ _) le_rfl
      _ ≤ ‖v 1 / z‖ + ‖(1 + m) * v 0‖ + ‖(v 0) ^ 2 / (2 : ℂ)‖ + ‖r‖ := by
        linarith [norm_sub_le (v 1 / z) ((1 + m) * v 0)]
      _ = ‖v 1‖ / ‖z‖ + ‖1 + m‖ * ‖v 0‖ + ‖v 0‖ ^ 2 / 2 + ‖r‖ := by
        rw [norm_div, norm_mul, norm_div, norm_pow, Complex.norm_ofNat]
      _ ≤ ‖v‖ / ‖z‖ + (1 + ‖m‖) * ‖v‖ + ‖v‖ ^ 2 / 2 + ‖r‖ := by gcongr
      _ = _ := by ring

def entranceBarrier (C ρ K L s : ℝ) : ℝ :=
  (C / ρ) * Real.exp ((7 / 4 : ℝ) * s + K * Real.exp (s - L))

lemma entranceBarrier_hasDerivAt (C ρ K L s : ℝ) :
    HasDerivAt (entranceBarrier C ρ K L)
      (((7 / 4 : ℝ) + K * Real.exp (s - L)) * entranceBarrier C ρ K L s) s := by
  have hd := ((((hasDerivAt_id s).const_mul (7 / 4 : ℝ)).add
    (((hasDerivAt_id s).sub_const L).exp.const_mul K)).exp).const_mul (C / ρ)
  convert hd using 1
  · rfl
  · unfold entranceBarrier
    dsimp only [id_eq, Pi.add_apply]
    ring

lemma entranceBarrier_lower {C ρ K L s : ℝ}
    (hC : 0 ≤ C) (hρ : 0 < ρ) (hK : 0 ≤ K) (hs : 0 ≤ s) :
    C / ρ ≤ entranceBarrier C ρ K L s := by
  unfold entranceBarrier
  have he : 1 ≤ Real.exp ((7 / 4 : ℝ) * s + K * Real.exp (s - L)) :=
    Real.one_le_exp_iff.mpr (by positivity)
  nlinarith [div_nonneg hC hρ.le]

/-- A genuine finite-interval nonlinear estimate. Regularity of the actual
PI solution is not asserted here: a later continuation argument must supply
the ordinary trajectory on each initial regular subinterval. -/
theorem reverse_error_barrier
    (z m r : ℝ → ℂ) (y : ℝ → Fin 2 → ℂ) {C ρ K R L : ℝ}
    (hρ : 16 ≤ ρ) (hK : 0 ≤ K) (hR : 0 ≤ R) (hC : 16 * R < C) (hCp : 0 < C)
    (hy : ContinuousOn y (Icc (0 : ℝ) L))
    (hd : ∀ s ∈ Ico (0 : ℝ) L,
      HasDerivWithinAt y (reverseErrorRHS (z s) (m s) (r s) (y s)) (Ici s) s)
    (hz : ∀ s ∈ Ico (0 : ℝ) L, ρ / 2 ≤ ‖z s‖)
    (hm : ∀ s ∈ Ico (0 : ℝ) L, ‖m s‖ ≤ K * Real.exp (s - L))
    (hr : ∀ s ∈ Ico (0 : ℝ) L, ‖r s‖ ≤ R / ρ)
    (hi : ‖y 0‖ ≤ C / ρ)
    (hsmall : ∀ s ∈ Icc (0 : ℝ) L, entranceBarrier C ρ K L s ≤ 1) :
    ∀ s ∈ Icc (0 : ℝ) L, ‖y s‖ ≤ entranceBarrier C ρ K L s := by
  have hρp : 0 < ρ := by linarith
  apply image_norm_le_of_norm_deriv_right_lt_deriv_boundary hy hd
    (hi.trans (entranceBarrier_lower hCp.le hρp hK le_rfl))
    (entranceBarrier_hasDerivAt C ρ K L)
  intro s hs heq
  have hB := entranceBarrier_lower (L := L) hCp.le hρp hK hs.1
  have hBs := hsmall s ⟨hs.1, hs.2.le⟩
  have hzn : 0 < ‖z s‖ := by linarith [hz s hs]
  have hiz : 1 / ‖z s‖ ≤ 2 / ρ := by
    apply (div_le_div_iff₀ hzn hρp).mpr
    linarith [hz s hs]
  have hn := reverseErrorRHS_norm (z s) (m s) (r s) (y s)
  rw [heq] at hn
  have hn' : ‖reverseErrorRHS (z s) (m s) (r s) (y s)‖ ≤
      (3 / 2 + 2 / ρ + K * Real.exp (s - L)) *
        entranceBarrier C ρ K L s + R / ρ := by
    apply hn.trans
    have hBp : 0 ≤ entranceBarrier C ρ K L s := (div_nonneg hCp.le hρp.le).trans hB
    nlinarith [hm s hs, hr s hs,
      mul_nonneg (sub_nonneg.mpr hiz) hBp,
      mul_nonneg (sub_nonneg.mpr (hm s hs)) hBp,
      mul_nonneg (sub_nonneg.mpr hBs) hBp]
  apply hn'.trans_lt
  have hquarter : (2 : ℝ) / ρ ≤ 1 / 8 := by
    apply (div_le_iff₀ hρp).mpr
    linarith
  have hpositive : R / ρ < (1 / 8 : ℝ) * entranceBarrier C ρ K L s := by
    have hh : R / ρ < (1 / 8 : ℝ) * (C / ρ) := by
      have hh0 : R < C / 8 := by nlinarith
      convert div_lt_div_of_pos_right hh0 hρp using 1
      ring
    exact hh.trans_le (mul_le_mul_of_nonneg_left hB (by norm_num))
  have hBp : 0 ≤ entranceBarrier C ρ K L s := (div_nonneg hCp.le hρp.le).trans hB
  nlinarith [mul_nonneg (sub_nonneg.mpr hquarter) hBp]

end WP.Analysis.PainleveLogEntrance
