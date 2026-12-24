import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevSaddleLaxGauge
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevNegativeDerivative

/-! Exact scaled phase in the window around the original double turning
point, on the same branch as the original spectral normalization. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex Filter
open PainleveInfinityActual PainlevePhaseInverseActual PainleveKapaevActual PainleveSpectralActual
open scoped Topology Matrix.Norms.Elementwise

private def saddleWindowRoot (z : ℂ) (t : ℝ) : ℂ :=
  branchRoot (3 + z / (t : ℂ) ^ 5)

private lemma sqrtThree_sq : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
  exact_mod_cast (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3))

private lemma sqrtThree_pos : 0 < Real.sqrt 3 := by positivity

private lemma ofReal_inv_tendsto_atTop :
    Tendsto (fun t : ℝ => (t : ℂ)⁻¹) atTop (𝓝 0) := by
  simpa only [ofReal_inv, ofReal_zero, Function.comp_def] using
    Complex.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_inv_atTop_zero : Tendsto (fun t : ℝ => t⁻¹) atTop (𝓝 0))

private lemma saddleWindowUnit_tendsto (z : ℂ) :
    Tendsto (fun t : ℝ => 3 + z / (t : ℂ) ^ 5) atTop (𝓝 3) := by
  simpa only [← inv_pow, div_eq_mul_inv, zero_pow (by decide : (5 : ℕ) ≠ 0),
    mul_zero, add_zero] using ((ofReal_inv_tendsto_atTop.pow 5).const_mul z).const_add 3

private lemma saddleWindowRoot_tendsto (z : ℂ) :
    Tendsto (saddleWindowRoot z) atTop (𝓝 (Real.sqrt 3 : ℂ)) := by
  have hu := saddleWindowUnit_tendsto z
  have hthree : (3 : ℂ) ∈ slitPlane := Or.inl (by norm_num)
  have hc := (branchRoot_hasDerivAt hthree).continuousAt.tendsto.comp hu
  have hroot : branchRoot (3 : ℂ) = (Real.sqrt 3 : ℂ) := by
    rw [← sqrtThree_sq]
    exact branchRoot_square_of_re_pos (by simpa only [ofReal_re] using sqrtThree_pos)
  change Tendsto (fun t : ℝ => branchRoot (3 + z / (t : ℂ) ^ 5)) atTop _
  simpa only [Function.comp_def, hroot] using hc

private lemma branchRoot_saddleWindow {z : ℂ} {t : ℝ}
    (ht : 0 < t) (hu : 0 < (saddleWindowRoot z t).re) :
    branchRoot ((t : ℂ) ^ 4 + z / (t : ℂ) + 2 * ((t ^ 4 : ℝ) : ℂ)) =
      (t : ℂ) ^ 2 * saddleWindowRoot z t := by
  have ht₀ : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
  have hs : (((t : ℂ) ^ 2) * saddleWindowRoot z t) ^ 2 =
      (t : ℂ) ^ 4 + z / (t : ℂ) + 2 * ((t ^ 4 : ℝ) : ℂ) := by
    rw [mul_pow, show saddleWindowRoot z t ^ 2 = 3 + z / (t : ℂ) ^ 5 from branchRoot_sq _]
    push_cast
    field_simp [ht₀]
    ring
  rw [← hs]
  apply branchRoot_square_of_re_pos
  rw [← ofReal_pow, re_ofReal_mul]
  exact mul_pos (sq_pos_of_pos ht) hu

private lemma saddleWindow_phase_factored {z : ℂ} {t : ℝ}
    (ht : 0 < t) (hu : 0 < (saddleWindowRoot z t).re) :
    let s : ℂ := Real.sqrt 3
    let u := saddleWindowRoot z t
    let d := u - s
    kapaevG (t ^ 4) ((t : ℂ) ^ 4 + z / (t : ℂ)) - kapaevG (t ^ 4) ((t : ℂ) ^ 4) =
      (z / (u + s)) ^ 2 * (12 * s + 20 * d + 4 * s * d ^ 2 + (4 / 5 : ℂ) * d ^ 3) := by
  dsimp only
  let s : ℂ := Real.sqrt 3
  let u := saddleWindowRoot z t
  let d := u - s
  have ht₀ : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
  have hb : 0 < s.re := by simpa only [s, ofReal_re] using sqrtThree_pos
  have h₃ : s ^ 2 = 3 := sqrtThree_sq
  have hp : (u + s) ≠ 0 := by
    intro h
    have := congrArg re h
    simp only [add_re, zero_re] at this
    change 0 < u.re at hu
    linarith
  have hcenter : branchRoot ((t : ℂ) ^ 4 + 2 * ((t ^ 4 : ℝ) : ℂ)) = (t : ℂ) ^ 2 * s := by
    simpa only [zero_div, add_zero, saddleWindowRoot, show branchRoot (3 : ℂ) = s by
      rw [← h₃]
      exact branchRoot_square_of_re_pos hb] using branchRoot_saddleWindow (z := 0) ht
        (by
          simp only [saddleWindowRoot, zero_div, add_zero, show branchRoot (3 : ℂ) = s by
            rw [← h₃]
            exact branchRoot_square_of_re_pos hb]
          exact hb)
  have hcancel : (t : ℂ) ^ 5 * d = z / (u + s) := by
    apply (eq_div_iff hp).mpr
    have hsq : u ^ 2 = 3 + z / (t : ℂ) ^ 5 := branchRoot_sq _
    calc
      _ = (t : ℂ) ^ 5 * (u ^ 2 - s ^ 2) := by dsimp only [d]; ring
      _ = z := by rw [hsq, h₃, add_sub_cancel_left, mul_div_cancel₀ _ (pow_ne_zero _ ht₀)]
  rw [kapaevG_root_form, kapaevG_root_form, branchRoot_saddleWindow ht hu, hcenter, ← hcancel]
  push_cast
  change (4 / 5 : ℂ) * ((t : ℂ) ^ 2 * u) ^ 5 -
      4 * (t : ℂ) ^ 4 * ((t : ℂ) ^ 2 * u) ^ 3 -
      ((4 / 5 : ℂ) * ((t : ℂ) ^ 2 * s) ^ 5 -
        4 * (t : ℂ) ^ 4 * ((t : ℂ) ^ 2 * s) ^ 3) =
    ((t : ℂ) ^ 5 * d) ^ 2 * (12 * s + 20 * d + 4 * s * d ^ 2 + (4 / 5 : ℂ) * d ^ 3)
  have hu' : u = d + s := by dsimp only [d]; ring
  rw [hu']
  linear_combination (8 * (t : ℂ) ^ 10 * d ^ 3 + 8 * (t : ℂ) ^ 10 * d ^ 2 * s +
    4 * (t : ℂ) ^ 10 * d * s ^ 2) * h₃

/-- In the original saddle scaling the exact shifted phase converges to its
quadratic normal form, with the original positive choice of square root. -/
theorem kapaevG_saddleWindow_tendsto (z : ℂ) :
    Tendsto (fun t : ℝ =>
      kapaevG (t ^ 4) ((t : ℂ) ^ 4 + z / (t : ℂ)) - kapaevG (t ^ 4) ((t : ℂ) ^ 4))
      atTop (𝓝 ((Real.sqrt 3 : ℂ) * z ^ 2)) := by
  let s : ℂ := Real.sqrt 3
  let d (t : ℝ) := saddleWindowRoot z t - s
  have hu : Tendsto (saddleWindowRoot z) atTop (𝓝 s) := saddleWindowRoot_tendsto z
  have hd : Tendsto d atTop (𝓝 0) := by simpa only [d, sub_self] using hu.sub_const s
  have hs : 0 < s.re := by simpa only [s, ofReal_re] using sqrtThree_pos
  have hne : s + s ≠ 0 := by
    intro h
    have he := congrArg re h
    simp only [add_re, zero_re] at he
    linarith
  have hratio : Tendsto (fun t => z / (saddleWindowRoot z t + s)) atTop (𝓝 (z / (s + s))) :=
    tendsto_const_nhds.div (hu.add_const s) hne
  have hP := (((hd.const_mul 20).const_add (12 * s)).add ((hd.pow 2).const_mul (4 * s))).add
    ((hd.pow 3).const_mul (4 / 5 : ℂ))
  have hP' : Tendsto (fun t => 12 * s + 20 * d t + 4 * s * d t ^ 2 + (4 / 5 : ℂ) * d t ^ 3)
      atTop (𝓝 (12 * s)) := by
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), zero_pow (by decide : (3 : ℕ) ≠ 0),
      mul_zero, add_zero] using hP
  have he : (z / (s + s)) ^ 2 * (12 * s) = s * z ^ 2 := by
    have hsq : (s + s) ^ 2 = 12 := calc
      _ = 4 * s ^ 2 := by ring
      _ = _ := by change 4 * ((Real.sqrt 3 : ℂ) ^ 2) = 12; rw [sqrtThree_sq]; norm_num
    rw [div_pow, div_mul_eq_mul_div, hsq]
    apply (div_eq_iff (by norm_num)).mpr
    ring
  have hf := (hratio.pow 2).mul hP'
  rw [he] at hf
  apply hf.congr'
  have hRe := continuous_re.continuousAt.tendsto.comp hu
  filter_upwards [eventually_gt_atTop (0 : ℝ), hRe.eventually (eventually_gt_nhds hs)] with t ht hut
  exact (saddleWindow_phase_factored ht hut).symm

private def negativeWindowParameter (t : ℝ) : ℂ := -6 * ((t : ℂ) ^ 4) ^ 2

private def negativeWindowDeviation (t : ℝ) : ℂ :=
  actualKapaevY 0 (negativeWindowParameter t) - (t : ℂ) ^ 4

private lemma negativeWindowDeviation_scaled_tendsto :
    Tendsto (fun t : ℝ => (t : ℂ) * negativeWindowDeviation t) atTop (𝓝 0) := by
  let r := Real.rpow 6 (-1 / 5 : ℝ)
  have hr : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  obtain ⟨C, hC, hB⟩ := actualKapaevY_negative_ray_bound
  have ht4 : Tendsto (fun t : ℝ => t ^ 4) atTop atTop := tendsto_pow_atTop (by decide)
  have h := (tendsto_inv_atTop_zero.pow 15).const_mul (C * ((6 * r) ^ 2)⁻¹)
  have hlim : Tendsto (fun t : ℝ => C * ((6 * r) ^ 2)⁻¹ * t⁻¹ ^ 15) atTop (𝓝 0) := by
    simpa only [zero_pow (by decide : (15 : ℕ) ≠ 0), mul_zero] using h
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_gt_atTop (0 : ℝ), ht4.eventually hB] with t ht hb
  have hb' : ‖negativeWindowDeviation t‖ ≤ C * (6 * r * (t ^ 4) ^ 2) ^ (-2 : ℝ) := by
    convert hb.2 using 1
    · simp only [negativeWindowDeviation, negativeWindowParameter, ofReal_pow]
    · rfl
  rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos ht]
  apply (mul_le_mul_of_nonneg_left hb' ht.le).trans_eq
  have hp : 0 ≤ 6 * r * (t ^ 4) ^ 2 := by positivity
  rw [show (-2 : ℝ) = -(2 : ℝ) by norm_num, Real.rpow_neg hp, Real.rpow_two]
  field_simp [ht.ne', hr.ne']

private lemma negativeWindowDerivative_tendsto :
    Tendsto (fun t : ℝ => deriv (actualKapaevY 0) (negativeWindowParameter t)) atTop (𝓝 0) := by
  obtain ⟨C, _, hB⟩ := actualKapaevY_negative_ray_derivative_bound
  have ht4 : Tendsto (fun t : ℝ => t ^ 4) atTop atTop := tendsto_pow_atTop (by decide)
  have h := (tendsto_inv_atTop_zero.comp ht4).const_mul C
  refine squeeze_zero_norm' ?_ (by simpa only [mul_zero] using h)
  filter_upwards [ht4.eventually hB] with t ht
  simpa only [negativeWindowParameter, ofReal_pow, Function.comp_def] using ht

/-- The actual negative-parameter spectral equation converges, in the
original scaled shifted gauge, to its quadratic-window differential model. -/
theorem actual_scaled_saddle_coefficient_tendsto (z : ℂ) :
    Tendsto (fun t : ℝ =>
      let a := t ^ 4
      let lam := (t : ℂ) ^ 4 + z / (t : ℂ)
      (t : ℂ)⁻¹ •
        (branchGaugeInv (lam + 2 * a) * actualLaxA 0 lam (negativeWindowParameter t) *
            branchGauge (lam + 2 * a) -
         branchGaugeInv (lam + 2 * a) * deriv (fun w : ℂ => branchGauge (w + 2 * a)) lam))
      atTop (𝓝 ((2 * (Real.sqrt 3 : ℂ) * z) • sigma3)) := by
  let u := saddleWindowRoot z
  let q (t : ℝ) : ℂ := 3 + z / (t : ℂ) ^ 5
  let e := negativeWindowDeviation
  let v (t : ℝ) := deriv (actualKapaevY 0) (negativeWindowParameter t)
  let E (t : ℝ) := (t : ℂ) * e t
  let V (t : ℝ) := (t : ℂ)⁻¹ * v t
  let c (t : ℝ) := 1 / (4 * (t : ℂ) ^ 5 * q t)
  let p (t : ℝ) := e t / (t : ℂ) ^ 4
  let B (t : ℝ) : Mat2 := !![-V t, 2 * E t * (q t + p t) / u t;
    -2 * E t * u t, V t]
  have hu := saddleWindowRoot_tendsto z
  have hq : Tendsto q atTop (𝓝 3) := saddleWindowUnit_tendsto z
  have hs : (0 : ℝ) < (Real.sqrt 3 : ℂ).re := sqrtThree_pos
  have hs0 : (Real.sqrt 3 : ℂ) ≠ 0 := ofReal_ne_zero.mpr sqrtThree_pos.ne'
  have hE : Tendsto E atTop (𝓝 0) := negativeWindowDeviation_scaled_tendsto
  have hV : Tendsto V atTop (𝓝 0) := by
    simpa only [zero_mul] using ofReal_inv_tendsto_atTop.mul negativeWindowDerivative_tendsto
  have hP : Tendsto p atTop (𝓝 0) := by
    have h := hE.mul (ofReal_inv_tendsto_atTop.pow 5)
    apply (show Tendsto (fun t => E t * (t : ℂ)⁻¹ ^ 5) atTop (𝓝 0) by
      simpa only [zero_mul] using h).congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    dsimp [E, p]
    field_simp [ofReal_ne_zero.mpr ht.ne']
  have hC : Tendsto c atTop (𝓝 0) := by
    have h := (ofReal_inv_tendsto_atTop.pow 5).div (hq.const_mul 4) (by norm_num)
    have h' : Tendsto (fun t : ℝ => (t : ℂ)⁻¹ ^ 5 / (4 * q t)) atTop (𝓝 0) := by
      simpa only [zero_pow (by decide : (5 : ℕ) ≠ 0), zero_div, Pi.div_def] using h
    apply h'.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    dsimp [c]
    field_simp [ofReal_ne_zero.mpr ht.ne']
  have hB : Tendsto B atTop (𝓝 0) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    fin_cases i <;> fin_cases j
    · simpa [B] using hV.neg
    · simpa [B, Pi.div_def, u] using ((hE.const_mul 2).mul (hq.add hP)).div hu hs0
    · simpa [B] using (hE.const_mul (-2)).mul hu
    · simpa [B] using hV
  have hDiag : Tendsto (fun t => (2 * u t * z) • sigma3) atTop
      (𝓝 ((2 * (Real.sqrt 3 : ℂ) * z) • sigma3)) :=
    ((hu.const_mul 2).mul_const z).smul tendsto_const_nhds
  have hR : Tendsto (fun t => infinityUnit * B t * infinityUnit) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_mul] using (hB.const_mul infinityUnit).mul_const infinityUnit
  have hGauge : Tendsto (fun t => c t • sigma1) atTop (𝓝 0) := by
    simpa only [zero_smul] using hC.smul
      (tendsto_const_nhds : Tendsto (fun _ : ℝ => sigma1) atTop (𝓝 sigma1))
  have hModel := (hDiag.add hR).sub hGauge
  simp only [add_zero, sub_zero] at hModel
  apply hModel.congr'
  have hRe := continuous_re.continuousAt.tendsto.comp hu
  filter_upwards [eventually_gt_atTop (0 : ℝ), hRe.eventually (eventually_gt_nhds hs)] with t ht hut
  let a := t ^ 4
  let lam := (t : ℂ) ^ 4 + z / (t : ℂ)
  have ht₀ : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
  have hqEq : lam + 2 * (a : ℂ) = (t : ℂ) ^ 4 * q t := by
    dsimp [a, lam, q]
    push_cast
    field_simp [ht₀]
    ring
  have huEq : branchRoot (lam + 2 * a) = (t : ℂ) ^ 2 * u t :=
    branchRoot_saddleWindow ht hut
  have hsquare : ((t : ℂ) ^ 2 * u t) ^ 2 = lam + 2 * a := by
    rw [mul_pow, show u t ^ 2 = q t from branchRoot_sq _, hqEq]
    ring
  have hpos : 0 < ((t : ℂ) ^ 2 * u t).re := by
    rw [← ofReal_pow, re_ofReal_mul]
    exact mul_pos (sq_pos_of_pos ht) hut
  have hslit : lam + 2 * a ∈ slitPlane := hsquare ▸ square_mem_slit_of_re_pos hpos
  change 0 < (u t).re at hut
  have hu₀ : u t ≠ 0 := fun hh => by rw [hh, zero_re] at hut; exact (lt_irrefl _ hut)
  have hy : lam + actualKapaevY 0 (negativeWindowParameter t) + a =
      (t : ℂ) ^ 4 * (q t + p t) := by
    dsimp [lam, a, q, p, e, negativeWindowDeviation]
    push_cast
    field_simp [ht₀]
    ring
  have hdiag : (t : ℂ)⁻¹ * deriv (kapaevG a) lam = 2 * u t * z := by
    rw [(kapaevG_hasDerivAt_saddle a hslit).deriv, huEq]
    dsimp [lam, a]
    push_cast
    field_simp [ht₀]
    ring
  have hGaugeCoeff : (t : ℂ)⁻¹ * (1 / (4 * (lam + 2 * a))) = c t := by
    rw [hqEq]
    dsimp [c]
    rw [div_eq_mul_inv]
    simp only [one_mul, mul_inv]
    ring
  have hScaledResidual :
      (t : ℂ)⁻¹ • (branchGaugeInv (lam + 2 * a) * actualSaddleLaxResidual 0 a lam *
          branchGauge (lam + 2 * a)) = infinityUnit * B t * infinityUnit := by
    rw [actualSaddleLaxResidual_shifted_gauge 0 a hslit]
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, huEq]
    have hz : (-6 * (a : ℂ) ^ 2) = negativeWindowParameter t := by
      simp [a, negativeWindowParameter, ofReal_pow]
    rw [hz, hy]
    congr 2
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.smul_apply, B, E, V, v, e, a, negativeWindowDeviation]
    all_goals field_simp [ht₀, hu₀]
  change _ = (t : ℂ)⁻¹ •
    (branchGaugeInv (lam + 2 * a) * actualLaxA 0 lam (negativeWindowParameter t) *
      branchGauge (lam + 2 * a) -
      branchGaugeInv (lam + 2 * a) * deriv (fun w : ℂ => branchGauge (w + 2 * a)) lam)
  rw [show negativeWindowParameter t = -6 * (a : ℂ) ^ 2 by
      simp [negativeWindowParameter, a, ofReal_pow],
    actual_saddle_gauge_coefficient 0 a hslit, saddleBranchGauge_log_derivative a hslit,
    smul_sub, smul_add, smul_smul, hdiag, hScaledResidual, smul_smul, hGaugeCoeff]

end WP.Analysis.PainleveKapaevSaddleActual
