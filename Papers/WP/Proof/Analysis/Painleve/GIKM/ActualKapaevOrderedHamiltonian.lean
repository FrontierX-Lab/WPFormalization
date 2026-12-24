import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevOrderedDerivatives
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! The squared Hamiltonian change is negligible in the original scalar connection limit. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex Filter Set MeasureTheory PainleveKapaevActual PainleveOrderedJumpActual
open scoped Topology

private def saddleDamping (a : ℝ) := Real.exp (-(48 / 5 : ℝ) * saddleScale a)

def kapaevOrderedSaddleWeight (a : ℝ) : ℂ := (Real.rpow a (1 / 4 : ℝ) : ℂ) * exp (-2 * kapaevG a a)

def kapaevOrderedScalarChange (a : ℝ) : ℂ :=
  actualKapaevY 0 (kapaevOrderedDeformation a) - actualKapaevY (-1) (kapaevOrderedDeformation a)

def kapaevOrderedHamiltonianChange (a : ℝ) : ℂ :=
  actualKapaevH 0 (kapaevOrderedDeformation a) - actualKapaevH (-1) (kapaevOrderedDeformation a)

private lemma saddleDamping_pos (a : ℝ) : 0 < saddleDamping a := Real.exp_pos _

private lemma norm_kapaevOrderedSaddleWeight_mul_damping {a : ℝ} (ha : 0 < a) :
    ‖kapaevOrderedSaddleWeight a‖ * saddleDamping a = Real.rpow a (1 / 4 : ℝ) := by
  have hp : 0 ≤ Real.rpow a (1 / 4 : ℝ) := Real.rpow_nonneg ha.le _
  rw [kapaevOrderedSaddleWeight, norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg hp, Complex.norm_exp,
    kapaevG_saddle ha, saddleDamping, mul_assoc, ← Real.exp_add]
  have hPhase : ((-2 : ℂ) * (↑(-(24 / 5 : ℝ) * saddleScale a) : ℂ)).re +
      -(48 / 5 : ℝ) * saddleScale a = 0 := by
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    norm_num
    ring
  rw [hPhase, Real.exp_zero, mul_one]

private lemma saddleScale_sub_ge {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    b - a ≤ saddleScale b - saddleScale a := by
  have ha₀ : 0 ≤ a := zero_le_one.trans ha
  have hb₀ : 0 ≤ b := ha₀.trans hab
  have hs : 1 ≤ Real.sqrt (3 * a) := Real.one_le_sqrt.mpr (by linarith only [ha])
  have hSq : b - a ≤ b ^ 2 - a ^ 2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hab) (show 0 ≤ b + a - 1 by linarith only [ha, hab])]
  calc
    _ ≤ b ^ 2 - a ^ 2 := hSq
    _ ≤ (b ^ 2 - a ^ 2) * Real.sqrt (3 * a) :=
      le_mul_of_one_le_right (sub_nonneg.mpr hab |>.trans hSq) hs
    _ ≤ _ := by
      unfold saddleScale
      rw [sub_mul]
      exact sub_le_sub_right (mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (by linarith only [hab])) (sq_nonneg b)) _

private lemma tendsto_pow_mul_saddleDamping (m : ℕ) :
    Tendsto (fun a : ℝ => a ^ m * saddleDamping a) atTop (𝓝 0) := by
  have hMajor := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero m
  refine squeeze_zero' ?_ ?_ hMajor
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with a ha
    exact mul_nonneg (pow_nonneg ha _) (saddleDamping_pos a).le
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with a ha
    have hA : a ≤ saddleScale a := by
      calc
        _ ≤ a ^ 2 := by nlinarith only [mul_nonneg (zero_le_one.trans ha) (sub_nonneg.mpr ha)]
        _ ≤ _ := le_mul_of_one_le_right (sq_nonneg _) (Real.one_le_sqrt.mpr (by linarith only [ha]))
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg (zero_le_one.trans ha) _)
    unfold saddleDamping
    exact Real.exp_le_exp.mpr (by linarith only [hA, ha])

private lemma exists_kapaevOrderedScalarChange_damping_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ a : ℝ in atTop, ‖kapaevOrderedScalarChange a‖ ≤ C * saddleDamping a := by
  let L : ℂ := (Real.sqrt 6 : ℂ)⁻¹ * piStokesMultiplier
  have hL : Tendsto (fun a : ℝ => kapaevOrderedSaddleWeight a * kapaevOrderedScalarChange a) atTop (𝓝 L) :=
    actualKapaevOrderedSaddle_tendsto
  refine ⟨‖L‖ + 1, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), hL.norm.eventually_lt_const (lt_add_one ‖L‖)] with a ha hB
  have h := mul_le_mul_of_nonneg_right hB.le (saddleDamping_pos a).le
  rw [norm_mul, mul_right_comm ‖kapaevOrderedSaddleWeight a‖, norm_kapaevOrderedSaddleWeight_mul_damping (zero_lt_one.trans_le ha)] at h
  exact (le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_rpow ha (by norm_num))).trans h

private lemma eventually_orderedScalar_norm_le :
    ∀ᶠ a : ℝ in atTop, ‖actualKapaevY 0 (kapaevOrderedDeformation a)‖ ≤ 2 * a ∧
      ‖actualKapaevY (-1) (kapaevOrderedDeformation a)‖ ≤ 2 * a := by
  obtain ⟨C, hC, hY⟩ := actualKapaevY_negative_ray_bound
  obtain ⟨D, hD, hΔ⟩ := exists_kapaevOrderedScalarChange_damping_bound
  let r := Real.rpow 6 (-1 / 5 : ℝ)
  have hr : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  have hGrow : Tendsto (fun a : ℝ => 6 * r * a ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)).const_mul_atTop (by positivity)
  have hAlg : Tendsto (fun a : ℝ => C * ((6 * r * a ^ 2) ^ (-2 : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_apply] using
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2)).comp hGrow).const_mul C
  have hExp : Tendsto (fun a : ℝ => D * saddleDamping a) atTop (𝓝 0) := by
    simpa only [pow_zero, one_mul, mul_zero] using (tendsto_pow_mul_saddleDamping 0).const_mul D
  filter_upwards [eventually_ge_atTop (1 : ℝ), hY, hΔ,
    hAlg.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2),
    hExp.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2)] with a ha hy hd hAlg' hExp'
  let y := actualKapaevY 0 (kapaevOrderedDeformation a)
  let z := actualKapaevY (-1) (kapaevOrderedDeformation a)
  have hy' : ‖y - (a : ℂ)‖ ≤ 1 / 2 := hy.2.trans hAlg'.le
  have hd' : ‖y - z‖ ≤ 1 / 2 := hd.trans hExp'.le
  have hNorm : ‖(a : ℂ)‖ = a := by rw [norm_real, Real.norm_eq_abs, abs_of_nonneg (zero_le_one.trans ha)]
  have hyN : ‖y‖ ≤ a + 1 / 2 := by
    have hT := norm_add_le (y - (a : ℂ)) (a : ℂ)
    rw [sub_add_cancel, hNorm] at hT
    linarith only [hT, hy']
  have hzN : ‖z‖ ≤ a + 1 := by
    have hT := norm_add_le y (-(y - z))
    rw [show y + -(y - z) = z by abel, norm_neg] at hT
    linarith only [hT, hd', hyN]
  exact ⟨hyN.trans (by linarith only [ha]), hzN.trans (by linarith only [ha])⟩

private lemma orderedHamiltonian_difference_bound {a : ℝ} (ha : 0 ≤ a)
    (hY : ‖actualKapaevY 0 (kapaevOrderedDeformation a)‖ ≤ 2 * a)
    (hZ : ‖actualKapaevY (-1) (kapaevOrderedDeformation a)‖ ≤ 2 * a) :
    ‖kapaevOrderedHamiltonianChange a‖ ≤
      (‖deriv (actualKapaevY 0) (kapaevOrderedDeformation a)‖ ^ 2 +
        ‖deriv (actualKapaevY (-1)) (kapaevOrderedDeformation a)‖ ^ 2) / 2 +
      30 * a ^ 2 * ‖kapaevOrderedScalarChange a‖ := by
  let p := kapaevOrderedDeformation a
  let y := actualKapaevY 0 p
  let z := actualKapaevY (-1) p
  let u := deriv (actualKapaevY 0) p
  let v := deriv (actualKapaevY (-1)) p
  have hP : ‖p‖ = 6 * a ^ 2 := by
    simp [p, kapaevOrderedDeformation, norm_mul, norm_pow, Real.norm_eq_abs, abs_of_nonneg ha]
  have hProd : ‖2 * (y ^ 2 + y * z + z ^ 2) + p‖ ≤ 30 * a ^ 2 := by
    rw [show (30 : ℝ) * a ^ 2 = 2 * ((2 * a) ^ 2 + (2 * a) * (2 * a) + (2 * a) ^ 2) + 6 * a ^ 2 by ring]
    refine (norm_add_le _ _).trans (add_le_add ?_ hP.le)
    rw [norm_mul, Complex.norm_two]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
    · rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg y) hY 2
    · rw [norm_mul]
      exact mul_le_mul hY hZ (norm_nonneg z) (by positivity)
    · rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg z) hZ 2
  have ht : kapaevOrderedHamiltonianChange a = (u ^ 2 - v ^ 2) / 2 -
      (2 * (y ^ 2 + y * z + z ^ 2) + p) * (y - z) := by
    unfold kapaevOrderedHamiltonianChange actualKapaevH
    change u ^ 2 / 2 - 2 * y ^ 3 - p * y - (v ^ 2 / 2 - 2 * z ^ 3 - p * z) = _
    ring
  rw [ht]
  apply (norm_sub_le _ _).trans
  rw [norm_div, Complex.norm_two, norm_mul]
  have hUV := norm_sub_le (u ^ 2) (v ^ 2)
  rw [norm_pow u 2, norm_pow v 2] at hUV
  exact add_le_add (div_le_div_of_nonneg_right hUV (by norm_num))
    (mul_le_mul_of_nonneg_right hProd (norm_nonneg _))

theorem tendsto_actualKapaevOrdered_hamiltonian_difference :
    Tendsto kapaevOrderedHamiltonianChange atTop (𝓝 0) := by
  obtain ⟨D, hD, hΔ⟩ := exists_kapaevOrderedScalarChange_damping_bound
  let U (a : ℝ) := ‖deriv (actualKapaevY 0) (kapaevOrderedDeformation a)‖
  let V (a : ℝ) := ‖deriv (actualKapaevY (-1)) (kapaevOrderedDeformation a)‖
  have hU : Tendsto U atTop (𝓝 0) := by simpa only [norm_zero] using tendsto_actualKapaevOrdered_left_deriv.norm
  have hV : Tendsto V atTop (𝓝 0) := by simpa only [norm_zero] using tendsto_actualKapaevOrdered_right_deriv.norm
  have hW : Tendsto (fun a : ℝ => (U a ^ 2 + V a ^ 2) / 2 + (30 * D) * (a ^ 2 * saddleDamping a))
      atTop (𝓝 0) := by
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero, zero_div, mul_zero] using
      (((hU.pow 2).add (hV.pow 2)).div_const 2).add ((tendsto_pow_mul_saddleDamping 2).const_mul (30 * D))
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hW
  filter_upwards [eventually_ge_atTop (0 : ℝ), eventually_orderedScalar_norm_le, hΔ] with a ha hY hd
  refine (orderedHamiltonian_difference_bound ha hY.1 hY.2).trans ?_
  change (U a ^ 2 + V a ^ 2) / 2 + 30 * a ^ 2 * ‖kapaevOrderedScalarChange a‖ ≤ _
  have h := mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ 30 * a ^ 2)
  exact add_le_add le_rfl (h.trans_eq (by ring : 30 * a ^ 2 * (D * saddleDamping a) =
    (30 * D) * (a ^ 2 * saddleDamping a)))

private lemma kapaevOrderedHamiltonianChange_hasDerivAt {a : ℝ}
    (h : kapaevOrderedDeformation a ∈ actualKapaevRegularSet 0 ∧
      kapaevOrderedDeformation a ∈ actualKapaevRegularSet (-1)) :
    HasDerivAt kapaevOrderedHamiltonianChange ((12 * (a : ℂ)) * kapaevOrderedScalarChange a) a := by
  have hParam : HasDerivAt (fun t : ℝ => -6 * t ^ 2) (-12 * a) a := by
    exact (((hasDerivAt_id a).pow 2).const_mul (-6)).congr_deriv (by simp; ring)
  have hParam' : HasDerivAt kapaevOrderedDeformation ((-12 * a : ℝ) : ℂ) a := by
    simpa only [kapaevOrderedDeformation, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat,
      Complex.ofReal_pow] using hParam.ofReal_comp
  have ht := ((actualKapaevH_hasDerivAt h.1).sub (actualKapaevH_hasDerivAt h.2)).scomp a hParam'
  apply ht.congr_deriv
  change ((-12 * a : ℝ) : ℂ) * (-actualKapaevY 0 (kapaevOrderedDeformation a) -
    -actualKapaevY (-1) (kapaevOrderedDeformation a)) = _
  unfold kapaevOrderedScalarChange
  push_cast
  ring

private lemma saddleDamping_later_le {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    saddleDamping b ≤ saddleDamping a * Real.exp (-8 * (b - a)) := by
  unfold saddleDamping
  rw [← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith only [saddleScale_sub_ge ha hab, sub_nonneg.mpr hab])

private lemma mul_saddleDamping_later_le {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    b * saddleDamping b ≤ (a + 1) * saddleDamping a * Real.exp (-4 * (b - a)) := by
  let d := b - a
  have hd : 0 ≤ d := sub_nonneg.mpr hab
  have hE : Real.exp (-4 * d) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hd])
  have hdE : d * Real.exp (-4 * d) ≤ 1 := by
    have h := (show d ≤ 4 * d + 1 by linarith only [hd]).trans (Real.add_one_le_exp _)
    rw [show -4 * d = -(4 * d) by ring, Real.exp_neg]
    exact (mul_inv_le_iff₀ (Real.exp_pos _)).mpr (by simpa only [one_mul] using h)
  have hTime : b * Real.exp (-4 * d) ≤ a + 1 := by
    rw [show b = a + d by dsimp only [d]; ring, add_mul]
    exact add_le_add (mul_le_of_le_one_right (zero_le_one.trans ha) hE) hdE
  calc
    _ ≤ b * (saddleDamping a * Real.exp (-8 * d)) :=
      mul_le_mul_of_nonneg_left (saddleDamping_later_le ha hab) (zero_le_one.trans (ha.trans hab))
    _ = (b * Real.exp (-4 * d)) * (saddleDamping a * Real.exp (-4 * d)) := by
      rw [show -8 * d = -4 * d + -4 * d by ring, Real.exp_add]
      ring
    _ ≤ (a + 1) * (saddleDamping a * Real.exp (-4 * d)) :=
      mul_le_mul_of_nonneg_right hTime (mul_nonneg (saddleDamping_pos a).le (Real.exp_pos _).le)
    _ = _ := by ring

private lemma exists_kapaevOrderedHamiltonianChange_damping_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ a : ℝ in atTop,
      ‖kapaevOrderedHamiltonianChange a‖ ≤ C * (a + 1) * saddleDamping a := by
  obtain ⟨D, hD, hΔ⟩ := exists_kapaevOrderedScalarChange_damping_bound
  obtain ⟨T, hT⟩ := eventually_atTop.mp (eventually_actualKapaevOrdered_regular.and hΔ)
  refine ⟨3 * D, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (max T 1)] with a ha
  have ha₁ : 1 ≤ a := (le_max_right _ _).trans ha
  have haT : T ≤ a := (le_max_left _ _).trans ha
  let f (t : ℝ) := (12 * (t : ℂ)) * kapaevOrderedScalarChange t
  let K := 12 * D * (a + 1) * saddleDamping a
  have hK : 0 ≤ K := by dsimp only [K]; positivity [saddleDamping_pos a]
  have hLimit : Tendsto (fun b => ‖kapaevOrderedHamiltonianChange b - kapaevOrderedHamiltonianChange a‖)
      atTop (𝓝 ‖-kapaevOrderedHamiltonianChange a‖) := by
    simpa only [zero_sub] using (tendsto_actualKapaevOrdered_hamiltonian_difference.sub_const _).norm
  rw [← norm_neg]
  apply le_of_tendsto hLimit
  filter_upwards [eventually_ge_atTop a] with b hb
  have hf : ContinuousOn f (Icc a b) := by
    apply ContinuousOn.mul (by fun_prop)
    intro t ht
    have hrs := (hT t (haT.trans ht.1)).1
    exact (((actualKapaevY_analytic_iff 0 _).mpr hrs.1).continuousAt.comp
      (by fun_prop : ContinuousAt kapaevOrderedDeformation t)).sub
      (((actualKapaevY_analytic_iff (-1) _).mpr hrs.2).continuousAt.comp
        (by fun_prop : ContinuousAt kapaevOrderedDeformation t)) |>.continuousWithinAt
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => kapaevOrderedHamiltonianChange_hasDerivAt (hT t (haT.trans ((uIcc_of_le hb ▸ ht).1))).1)
    (hf.intervalIntegrable_of_Icc hb)
  let g (t : ℝ) := K * Real.exp (-4 * (t - a))
  have hG : Continuous g := by dsimp only [g]; fun_prop
  have hNorm : ‖∫ t in a..b, f t‖ ≤ ∫ t in a..b, g t := by
    apply intervalIntegral.norm_integral_le_of_norm_le hb _ (hG.intervalIntegrable _ _)
    exact .of_forall fun t ht => by
      have htA := ht.1.le
      have ht0 := zero_le_one.trans (ha₁.trans htA)
      have hd := (hT t (haT.trans htA)).2
      dsimp only [f, g, K]
      rw [norm_mul, norm_mul, show ‖(12 : ℂ)‖ = 12 by norm_num, norm_real, Real.norm_eq_abs, abs_of_nonneg ht0]
      calc
        _ ≤ (12 * t) * (D * saddleDamping t) := mul_le_mul_of_nonneg_left hd (by positivity)
        _ = (12 * D) * (t * saddleDamping t) := by ring
        _ ≤ (12 * D) * ((a + 1) * saddleDamping a * Real.exp (-4 * (t - a))) :=
          mul_le_mul_of_nonneg_left (mul_saddleDamping_later_le ha₁ htA) (by positivity)
        _ = _ := by ring
  have hInt : (∫ t in a..b, g t) = (K / 4) * (1 - Real.exp (-4 * (b - a))) := by
    have hg (t : ℝ) : HasDerivAt (fun t => -(K / 4) * Real.exp (-4 * (t - a))) (g t) t := by
      apply ((((hasDerivAt_id t).sub_const a).const_mul (-4)).exp.const_mul (- (K / 4))).congr_deriv
      simp only [g, id_eq]
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hg t) (hG.intervalIntegrable _ _)]
    rw [sub_self, mul_zero, Real.exp_zero]
    ring
  rw [hFTC] at hNorm
  refine hNorm.trans (hInt.le.trans ?_)
  calc
    _ ≤ (K / 4) * 1 := mul_le_mul_of_nonneg_left (sub_le_self _ (Real.exp_pos _).le) (by positivity)
    _ = _ := by dsimp only [K]; ring

/-- The exact squared Hamiltonian term in the original spectral coefficient vanishes at saddle scale. -/
theorem tendsto_weighted_kapaevOrdered_hamiltonian_difference_sq :
    Tendsto (fun a : ℝ => kapaevOrderedSaddleWeight a * kapaevOrderedHamiltonianChange a ^ 2) atTop (𝓝 0) := by
  obtain ⟨C, hC, hB⟩ := exists_kapaevOrderedHamiltonianChange_damping_bound
  have hM : Tendsto (fun a : ℝ => (4 * C ^ 2) * (a ^ 3 * saddleDamping a)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_mul_saddleDamping 3).const_mul (4 * C ^ 2)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hM
  filter_upwards [eventually_ge_atTop (1 : ℝ), hB] with a ha hBound
  have hA := zero_lt_one.trans_le ha
  have hExp := (saddleDamping_pos a).le
  have hP : Real.rpow a (1 / 4 : ℝ) ≤ a := by
    simpa only [Real.rpow_eq_pow, Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le ha (by norm_num : (1 / 4 : ℝ) ≤ 1)
  rw [norm_mul, norm_pow]
  calc
    _ ≤ ‖kapaevOrderedSaddleWeight a‖ * (C * (a + 1) * saddleDamping a) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hBound 2) (norm_nonneg _)
    _ = (‖kapaevOrderedSaddleWeight a‖ * saddleDamping a) * (C ^ 2 * (a + 1) ^ 2 * saddleDamping a) := by ring
    _ ≤ a * (C ^ 2 * (2 * a) ^ 2 * saddleDamping a) := by
      rw [norm_kapaevOrderedSaddleWeight_mul_damping hA]
      exact mul_le_mul hP (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (by linarith only [ha]) 2) (sq_nonneg _)) hExp)
        (by positivity) hA.le
    _ = _ := by ring

theorem tendsto_kapaevOrdered_actual_ratio_coefficient :
    Tendsto (fun a : ℝ => kapaevOrderedSaddleWeight a * ((kapaevOrderedScalarChange a - kapaevOrderedHamiltonianChange a ^ 2) / 2))
      atTop (𝓝 (((Real.sqrt 6 : ℂ)⁻¹ * piStokesMultiplier) / 2)) := by
  have hS : Tendsto (fun a : ℝ => kapaevOrderedSaddleWeight a * kapaevOrderedScalarChange a)
      atTop (𝓝 ((Real.sqrt 6 : ℂ)⁻¹ * piStokesMultiplier)) := actualKapaevOrderedSaddle_tendsto
  have h := (hS.sub tendsto_weighted_kapaevOrdered_hamiltonian_difference_sq).div_const (2 : ℂ)
  simpa only [sub_zero, ← mul_sub, mul_div_assoc] using h

private lemma exists_actualKapaevOrdered_left_H_bare_bound :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ a : ℝ in atTop,
      ‖actualKapaevH 0 (kapaevOrderedDeformation a) - 4 * (a : ℂ) ^ 3‖ ≤ K / a ^ 2 := by
  obtain ⟨B, hB, hV⟩ := actualKapaevY_negative_ray_bound
  obtain ⟨C, hC, hU⟩ := actualKapaevY_negative_ray_derivative_bound
  let r := Real.rpow 6 (-1 / 5 : ℝ)
  have hr : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  let D := B * (6 * r)⁻¹ ^ 2
  have hD : 0 < D := by dsimp only [D]; positivity
  refine ⟨C ^ 2 / 2 + 6 * D ^ 2 + 2 * D ^ 3, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), hV, hU] with a ha hv hu
  have hA := zero_lt_one.trans_le ha
  let y := actualKapaevY 0 (kapaevOrderedDeformation a)
  let v := deriv (actualKapaevY 0) (kapaevOrderedDeformation a)
  let d := y - (a : ℂ)
  have hV' : ‖d‖ ≤ D / a ^ 4 := by
    refine hv.2.trans_eq ?_
    change B * ((6 * r * a ^ 2) ^ (-2 : ℝ)) = D / a ^ 4
    rw [show (-2 : ℝ) = -(2 : ℝ) by norm_num, Real.rpow_neg (by positivity), Real.rpow_two]
    dsimp only [D]
    field_simp [hr.ne', hA.ne']
  have hVw : ‖d‖ ≤ D / a ^ 2 :=
    hV'.trans (div_le_div_of_nonneg_left hD.le (sq_pos_of_pos hA)
      (pow_le_pow_right₀ ha (by decide : 2 ≤ (4 : ℕ))))
  have hV1 : ‖d‖ ≤ D / a :=
    hVw.trans (div_le_div_of_nonneg_left hD.le hA
      (by simpa only [pow_one] using pow_le_pow_right₀ ha (by decide : 1 ≤ (2 : ℕ))))
  have hV0 : ‖d‖ ≤ D := hV1.trans (div_le_self hD.le ha)
  have hEq : actualKapaevH 0 (kapaevOrderedDeformation a) - 4 * (a : ℂ) ^ 3 =
      v ^ 2 / 2 - (6 * (a : ℂ) * d ^ 2 + 2 * d ^ 3) := by
    unfold actualKapaevH
    change v ^ 2 / 2 - 2 * y ^ 3 - kapaevOrderedDeformation a * y - 4 * (a : ℂ) ^ 3 = _
    dsimp only [kapaevOrderedDeformation, d]
    ring
  have hNormA : ‖(a : ℂ)‖ = a := by rw [norm_real, Real.norm_eq_abs, abs_of_pos hA]
  rw [hEq]
  have hU' : ‖v ^ 2 / 2‖ ≤ (C * a⁻¹) ^ 2 / 2 := by
    rw [norm_div, norm_pow, Complex.norm_two]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg v) hu 2) (by norm_num)
  have hSq : ‖d‖ ^ 2 ≤ (D / a) * (D / a ^ 2) := by
    rw [pow_two]
    exact mul_le_mul hV1 hVw (norm_nonneg d) (by positivity)
  have hCube : ‖d‖ ^ 3 ≤ D * D * (D / a ^ 2) := by
    rw [pow_succ, pow_two]
    exact mul_le_mul (mul_le_mul hV0 hV0 (norm_nonneg d) hD.le) hVw (norm_nonneg d) (by positivity)
  have hD' : ‖6 * (a : ℂ) * d ^ 2 + 2 * d ^ 3‖ ≤
      6 * a * ((D / a) * (D / a ^ 2)) + 2 * (D * D * (D / a ^ 2)) := by
    apply (norm_add_le _ _).trans
    simp only [norm_mul, norm_pow, Complex.norm_ofNat, hNormA]
    exact add_le_add (mul_le_mul_of_nonneg_left hSq (by positivity))
      (mul_le_mul_of_nonneg_left hCube (by norm_num))
  exact (norm_sub_le _ _).trans ((add_le_add hU' hD').trans_eq (by field_simp [hA.ne']; ring))

/-- Both literal Hamiltonians agree with the bare value to inverse-square accuracy. -/
theorem exists_actualKapaevOrdered_H_bare_bound :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ a : ℝ in atTop,
      ‖actualKapaevH 0 (kapaevOrderedDeformation a) - 4 * (a : ℂ) ^ 3‖ ≤ K / a ^ 2 ∧
      ‖actualKapaevH (-1) (kapaevOrderedDeformation a) - 4 * (a : ℂ) ^ 3‖ ≤ K / a ^ 2 := by
  obtain ⟨K, hK, hLeft⟩ := exists_actualKapaevOrdered_left_H_bare_bound
  obtain ⟨D, hD, hDiff⟩ := exists_kapaevOrderedHamiltonianChange_damping_bound
  have hT : Tendsto (fun a : ℝ => (2 * D) * (a ^ 3 * saddleDamping a)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_mul_saddleDamping 3).const_mul (2 * D)
  refine ⟨K + 1, by positivity, ?_⟩
  filter_upwards [hLeft, hDiff, eventually_ge_atTop (1 : ℝ), hT.eventually_lt_const zero_lt_one]
    with a hL hΔ ha ht
  have hA := zero_lt_one.trans_le ha
  have hST : D * (a + 1) * saddleDamping a ≤ (2 * D) * (a * saddleDamping a) :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith only [ha] : a + 1 ≤ 2 * a)
      hD.le) (saddleDamping_pos a).le).trans_eq (by ring)
  have hΔ' : ‖kapaevOrderedHamiltonianChange a‖ ≤ 1 / a ^ 2 := by
    apply (le_div_iff₀ (sq_pos_of_pos hA)).mpr
    calc
      _ ≤ ((2 * D) * (a * saddleDamping a)) * a ^ 2 :=
        mul_le_mul_of_nonneg_right (hΔ.trans hST) (sq_nonneg _)
      _ = (2 * D) * (a ^ 3 * saddleDamping a) := by ring
      _ ≤ 1 := ht.le
  constructor
  · exact hL.trans (div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (sq_nonneg _))
  · have hE : actualKapaevH (-1) (kapaevOrderedDeformation a) - 4 * (a : ℂ) ^ 3 =
        (actualKapaevH 0 (kapaevOrderedDeformation a) - 4 * (a : ℂ) ^ 3) - kapaevOrderedHamiltonianChange a := by
      unfold kapaevOrderedHamiltonianChange
      abel
    rw [hE]
    exact (norm_sub_le _ _).trans ((add_le_add hL hΔ').trans_eq (by ring))

end WP.Analysis.PainleveKapaevSaddleActual
