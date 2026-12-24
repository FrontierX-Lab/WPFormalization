import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualLiftedSpectralAngle
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevSaddleLaxGauge

/-! The original saddle outer gauge in the lifted shifted spectral coordinate. -/

noncomputable section
set_option autoImplicit false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex Matrix Set Filter PainleveInfinityActual PainleveKapaevActual
open PainleveSpectralConeActual PainleveVerticalActual PainlevePhaseInverseActual
open scoped Topology Matrix.Norms.Elementwise

/-- The literal shifted saddle phase on the lifted angle about the original simple turning point. -/
def liftedKapaevSaddlePhase (a r θ : ℝ) : ℂ :=
  let u := liftedSpectralQuarter r θ ^ 2
  (4 / 5 : ℂ) * u ^ 5 - 4 * (a : ℂ) * u ^ 3

lemma liftedKapaevSaddlePhase_eq {r θ : ℝ} (a : ℝ) (hr : 0 < r)
    (hθ : θ ∈ Ioc (-Real.pi) Real.pi) :
    liftedKapaevSaddlePhase a r θ = kapaevG a (spectralConeRay r θ - 2 * (a : ℂ)) := by
  rw [liftedKapaevSaddlePhase, kapaevG_root_form, sub_add_cancel,
    liftedSpectralQuarter_eq_branchQuarter hr hθ, branchQuarter_sq]

lemma liftedKapaevSaddlePhase_full_turn (a r θ : ℝ) :
    liftedKapaevSaddlePhase a r (θ + 2 * Real.pi) = -liftedKapaevSaddlePhase a r θ := by
  unfold liftedKapaevSaddlePhase
  rw [liftedSpectralQuarter_full_turn, mul_pow, I_sq]
  ring

/-- The shifted gauge and its exact exponential before the residual correction. -/
def liftedKapaevSaddleFrame (a r θ : ℝ) : Mat2 :=
  liftedSpectralGauge r θ * phaseDiagonal (liftedKapaevSaddlePhase a r θ)

theorem liftedKapaevSaddleFrame_eq {r θ : ℝ} (a : ℝ) (hr : 0 < r)
    (hθ : θ ∈ Ioc (-Real.pi) Real.pi) :
    liftedKapaevSaddleFrame a r θ =
      branchGauge (spectralConeRay r θ) *
        phaseDiagonal (kapaevG a (spectralConeRay r θ - 2 * (a : ℂ))) := by
  rw [liftedKapaevSaddleFrame, liftedSpectralGauge_eq_branchGauge hr hθ,
    liftedKapaevSaddlePhase_eq a hr hθ]

private lemma fullTurn_mul_phase (w : ℂ) :
    (I • sigma1) * phaseDiagonal (-w) = phaseDiagonal w * (I • sigma1) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [phaseDiagonal, sigma1, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]

/-- The same right full-turn factor as the actual entire spectral frames
also holds in the shifted phase and gauge. -/
theorem liftedKapaevSaddleFrame_full_turn (a r θ : ℝ) :
    liftedKapaevSaddleFrame a r (θ + 2 * Real.pi) =
      liftedKapaevSaddleFrame a r θ * (I • sigma1) := by
  rw [liftedKapaevSaddleFrame, liftedKapaevSaddleFrame, liftedSpectralGauge_full_turn,
    liftedKapaevSaddlePhase_full_turn, mul_assoc, fullTurn_mul_phase, ← mul_assoc]

theorem liftedKapaevSaddleFrame_cut_jump (a r : ℝ) :
    liftedKapaevSaddleFrame a r Real.pi =
      liftedKapaevSaddleFrame a r (-Real.pi) * (I • sigma1) := by
  simpa only [show -Real.pi + 2 * Real.pi = Real.pi by ring] using
    liftedKapaevSaddleFrame_full_turn a r (-Real.pi)

/-- The difference of the shifted and original phases has a cubic
difference-root factor, after the two leading terms cancel exactly. -/
theorem kapaevG_sub_infinityTheta_factor (a : ℝ) (z : ℂ) :
    let u := branchRoot (z + 2 * a)
    let v := branchRoot z
    kapaevG a z - infinityTheta (-6 * (a : ℂ) ^ 2) z =
      -((u - v) ^ 3 * (4 * v ^ 2 + (9 / 2 : ℂ) * v * (u - v) + (6 / 5 : ℂ) * (u - v) ^ 2)) := by
  let u := branchRoot (z + 2 * (a : ℂ))
  let v := branchRoot z
  have hA : (a : ℂ) = (u ^ 2 - v ^ 2) / 2 := by
    dsimp only [u, v]
    rw [branchRoot_sq, branchRoot_sq]
    ring
  rw [kapaevG_root_form, infinityTheta_root_form]
  change (4 / 5 : ℂ) * u ^ 5 - 4 * (a : ℂ) * u ^ 3 -
      ((4 / 5 : ℂ) * v ^ 5 + (-6 * (a : ℂ) ^ 2) * v) =
      -((u - v) ^ 3 * (4 * v ^ 2 + (9 / 2 : ℂ) * v * (u - v) + (6 / 5 : ℂ) * (u - v) ^ 2))
  rw [hA]
  ring

private lemma branchRoot_positive_square_mul {t : ℝ} {w : ℂ} (ht : 0 < t) (hw : w ≠ 0) :
    branchRoot (((t ^ 2 : ℝ) : ℂ) * w) = (t : ℂ) * branchRoot w := by
  have he : branchRoot ((t ^ 2 : ℝ) : ℂ) = (t : ℂ) := by
    rw [ofReal_pow]
    exact branchRoot_square_of_re_pos (by simpa only [ofReal_re] using ht)
  unfold branchRoot
  rw [ofReal_mul_cpow (sq_pos_of_pos ht) hw]
  exact congrArg (fun z : ℂ => z * (w ^ (1 / 2 : ℂ))) he

private lemma spectralUnit_mem_slitPlane {θ : ℝ} (hθ : θ ∈ Ioo (-Real.pi) Real.pi) :
    exp (I * (θ : ℂ)) ∈ slitPlane := by
  have hθIm : (I * (θ : ℂ)).im = θ := by simp [Complex.mul_im]
  have hl : -Real.pi < (I * (θ : ℂ)).im := by rw [hθIm]; exact hθ.1
  have hr : (I * (θ : ℂ)).im ≤ Real.pi := by rw [hθIm]; exact hθ.2.le
  have hlw := congrArg im (Complex.log_exp hl hr)
  rw [Complex.log_im, hθIm] at hlw
  exact mem_slitPlane_iff_arg.mpr ⟨by rw [hlw]; exact hθ.2.ne, exp_ne_zero _⟩

private lemma tendsto_realCast_inv_atTop : Tendsto (fun t : ℝ => (t : ℂ)⁻¹) atTop (𝓝 0) := by
  have h0 : ContinuousAt (fun t : ℝ => (t : ℂ)) 0 := Complex.continuous_ofReal.continuousAt
  simpa only [ofReal_inv, ofReal_zero, Function.comp_def] using
    h0.tendsto.comp (tendsto_inv_atTop_zero : Tendsto (fun t : ℝ => t⁻¹) atTop (𝓝 0))

/-- The first coefficient of the shifted saddle phase in the original square-root coordinate. -/
theorem kapaevG_sub_infinityTheta_spectralRay_firstCoefficient (a : ℝ) {θ : ℝ}
    (hθ : θ ∈ Ioo (-Real.pi) Real.pi) :
    Tendsto (fun t : ℝ => let z := spectralConeRay (t ^ 2) θ
      branchRoot z * (kapaevG a z - infinityTheta (-6 * (a : ℂ) ^ 2) z)) atTop
      (𝓝 (-(4 * (a : ℂ) ^ 3))) := by
  let w := exp (I * (θ : ℂ))
  let v := branchRoot w
  let Q (t : ℝ) := w + 2 * (a : ℂ) / (t : ℂ) ^ 2
  let U (t : ℝ) := branchRoot (Q t)
  let d (t : ℝ) := (2 * (a : ℂ)) / (U t + v)
  have hw : w ∈ slitPlane := spectralUnit_mem_slitPlane hθ
  have hv : v ≠ 0 := branchRoot_ne_zero (slitPlane_ne_zero hw)
  have hvv : v + v ≠ 0 := by rw [← two_mul]; exact mul_ne_zero (by norm_num) hv
  have hInv := tendsto_realCast_inv_atTop
  have hQ : Tendsto Q atTop (𝓝 w) := by
    simpa only [Q, div_eq_mul_inv, inv_pow, zero_pow (by decide : (2 : ℕ) ≠ 0),
      mul_zero, add_zero] using (((hInv.pow 2).const_mul (2 * (a : ℂ))).const_add w)
  have hU : Tendsto U atTop (𝓝 v) :=
    (branchRoot_hasDerivAt hw).continuousAt.tendsto.comp hQ
  have hD : Tendsto d atTop (𝓝 ((2 * (a : ℂ)) / (v + v))) :=
    tendsto_const_nhds.div (hU.add_const v) hvv
  have hA := ((hD.mul (hInv.pow 2)).const_mul ((9 / 2 : ℂ) * v)).const_add (4 * v ^ 2)
  have hB := ((hD.pow 2).mul (hInv.pow 4)).const_mul (6 / 5 : ℂ)
  have hResult := (((hD.pow 3).mul (hA.add hB)).const_mul v).neg
  have hC : -(v * (((2 * (a : ℂ)) / (v + v)) ^ 3 * (4 * v ^ 2))) =
      -(4 * (a : ℂ) ^ 3) := by
    rw [← two_mul v, mul_div_mul_left _ _ (by norm_num : (2 : ℂ) ≠ 0)]
    field_simp [hv]
  have hLimit : Tendsto (fun t : ℝ => -(v * ((d t) ^ 3 *
      (4 * v ^ 2 + (9 / 2 : ℂ) * v * (d t * (t : ℂ)⁻¹ ^ 2) +
        (6 / 5 : ℂ) * ((d t) ^ 2 * (t : ℂ)⁻¹ ^ 4))))) atTop
      (𝓝 (-(4 * (a : ℂ) ^ 3))) := by
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), zero_pow (by decide : (4 : ℕ) ≠ 0),
      mul_zero, zero_mul, neg_zero, add_zero, hC] using hResult
  apply hLimit.congr'
  have hQslit := hQ.eventually (isOpen_slitPlane.mem_nhds hw)
  have hvv' : ∀ᶠ t : ℝ in atTop, U t + v ≠ 0 :=
    (hU.add_const v).eventually (isOpen_compl_singleton.mem_nhds hvv)
  filter_upwards [eventually_gt_atTop (0 : ℝ), hQslit, hvv'] with t ht hQt hUt
  let z := spectralConeRay (t ^ 2) θ
  let x := (t : ℂ) * U t
  let y := (t : ℂ) * v
  have ht₀ : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
  have hz : z = ((t ^ 2 : ℝ) : ℂ) * w := rfl
  have hZ : z + 2 * (a : ℂ) = ((t ^ 2 : ℝ) : ℂ) * Q t := by
    rw [hz]
    dsimp only [Q]
    push_cast
    field_simp [ht₀]
  have hx : branchRoot (z + 2 * (a : ℂ)) = x := by
    rw [hZ]
    exact branchRoot_positive_square_mul ht (slitPlane_ne_zero hQt)
  have hy : branchRoot z = y := by
    rw [hz]
    exact branchRoot_positive_square_mul ht (slitPlane_ne_zero hw)
  have hD' : x - y = d t / (t : ℂ) := by
    have hX : x ^ 2 = z + 2 * (a : ℂ) := by rw [← hx, branchRoot_sq]
    have hY : y ^ 2 = z := by rw [← hy, branchRoot_sq]
    have hxy : x + y ≠ 0 := by
      dsimp only [x, y]
      rw [← mul_add]
      exact mul_ne_zero ht₀ hUt
    calc
      _ = (2 * (a : ℂ)) / (x + y) := by
        apply (eq_div_iff hxy).mpr
        rw [show (x - y) * (x + y) = x ^ 2 - y ^ 2 by ring, hX, hY]
        ring
      _ = _ := by
        dsimp only [x, y, d]
        rw [← mul_add, mul_comm (t : ℂ), div_mul_eq_div_div]
  change _ = branchRoot z * (kapaevG a z - infinityTheta (-6 * (a : ℂ) ^ 2) z)
  rw [kapaevG_sub_infinityTheta_factor a z, hx, hy, hD']
  dsimp only [y]
  field_simp [ht₀]

/-- The shifted phase has the same exponential normalization as the
original Lax phase along every interior principal spectral ray. -/
theorem kapaevG_sub_infinityTheta_spectralRay_tendsto (a : ℝ) {θ : ℝ}
    (hθ : θ ∈ Ioo (-Real.pi) Real.pi) :
    Tendsto (fun t : ℝ => kapaevG a (spectralConeRay (t ^ 2) θ) -
      infinityTheta (-6 * (a : ℂ) ^ 2) (spectralConeRay (t ^ 2) θ)) atTop (𝓝 0) := by
  let w := exp (I * (θ : ℂ))
  let v := branchRoot w
  have hw : w ∈ slitPlane := spectralUnit_mem_slitPlane hθ
  have hv : v ≠ 0 := branchRoot_ne_zero (slitPlane_ne_zero hw)
  have hInv : Tendsto (fun t : ℝ => ((t : ℂ) * v)⁻¹) atTop (𝓝 0) := by
    simpa only [_root_.mul_inv_rev, mul_zero] using tendsto_realCast_inv_atTop.const_mul v⁻¹
  have hF := kapaevG_sub_infinityTheta_spectralRay_firstCoefficient a hθ
  have h0 := hInv.mul hF
  rw [zero_mul] at h0
  apply h0.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  let z := spectralConeRay (t ^ 2) θ
  have hvz : branchRoot z = (t : ℂ) * v :=
    branchRoot_positive_square_mul ht (slitPlane_ne_zero hw)
  have hNZ : (t : ℂ) * v ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr ht.ne') hv
  change ((t : ℂ) * v)⁻¹ * (branchRoot z *
    (kapaevG a z - infinityTheta (-6 * (a : ℂ) ^ 2) z)) = _
  rw [hvz, ← mul_assoc, inv_mul_cancel₀ hNZ, one_mul]

private lemma branchQuarter_positive_square_mul {t : ℝ} {w : ℂ} (ht : 0 < t) (hw : w ≠ 0) :
    branchQuarter (((t ^ 2 : ℝ) : ℂ) * w) = branchQuarter ((t ^ 2 : ℝ) : ℂ) * branchQuarter w := by
  unfold branchQuarter
  exact ofReal_mul_cpow (sq_pos_of_pos ht) hw _

private lemma branchGauge_comparison (z w : ℂ) :
    branchGaugeInv z * branchGauge w = infinityUnit *
      (!![(branchQuarter z)⁻¹ * branchQuarter w, 0; 0,
        branchQuarter z * (branchQuarter w)⁻¹] : Mat2) * infinityUnit := by
  let B : Mat2 := !![(branchQuarter z)⁻¹, 0; 0, branchQuarter z]
  let C : Mat2 := !![branchQuarter w, 0; 0, (branchQuarter w)⁻¹]
  have hD : B * C = (!![(branchQuarter z)⁻¹ * branchQuarter w, 0; 0,
      branchQuarter z * (branchQuarter w)⁻¹] : Mat2) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [B, C, Matrix.mul_apply, Fin.sum_univ_two]
  change (infinityUnit * B) * (C * infinityUnit) = _
  calc
    _ = infinityUnit * (B * C) * infinityUnit := by simp only [mul_assoc]
    _ = _ := by rw [hD]

/-- The shifted and original quarter-root gauges have the same
normalization along any interior principal spectral ray. -/
theorem tendsto_kapaevShiftedGauge_relative (a : ℝ) {θ : ℝ}
    (hθ : θ ∈ Ioo (-Real.pi) Real.pi) :
    Tendsto (fun t : ℝ =>
      let z := spectralConeRay (t ^ 2) θ
      branchGaugeInv z * branchGauge (z + 2 * a)) atTop (𝓝 1) := by
  let w := exp (I * (θ : ℂ))
  let Q (t : ℝ) := w + 2 * (a : ℂ) / (t : ℂ) ^ 2
  let U := fun t => branchQuarter (Q t)
  let V := branchQuarter w
  have hw : w ∈ slitPlane := spectralUnit_mem_slitPlane hθ
  have hV : V ≠ 0 := branchQuarter_ne_zero (slitPlane_ne_zero hw)
  have hInv : Tendsto (fun t : ℝ => (t : ℂ)⁻¹) atTop (𝓝 0) := by
    have h0 : ContinuousAt (fun t : ℝ => (t : ℂ)) 0 :=
      Complex.continuous_ofReal.continuousAt
    simpa only [ofReal_inv, ofReal_zero, Function.comp_def] using
      h0.tendsto.comp (tendsto_inv_atTop_zero : Tendsto (fun t : ℝ => t⁻¹) atTop (𝓝 0))
  have hQ : Tendsto Q atTop (𝓝 w) := by
    simpa only [Q, div_eq_mul_inv, inv_pow, zero_pow (by decide : (2 : ℕ) ≠ 0),
      mul_zero, add_zero] using (((hInv.pow 2).const_mul (2 * (a : ℂ))).const_add w)
  have hU : Tendsto U atTop (𝓝 V) := (branchQuarter_hasDerivAt hw).continuousAt.tendsto.comp hQ
  let A (t : ℝ) : Mat2 := !![U t / V, 0; 0, V / U t]
  have hA : Tendsto A atTop (𝓝 (1 : Mat2)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    fin_cases i <;> fin_cases j
    · change Tendsto (fun t => U t / V) atTop (𝓝 (1 : ℂ))
      simpa only [div_self hV] using hU.div_const V
    · exact tendsto_const_nhds
    · exact tendsto_const_nhds
    · change Tendsto (fun t => V / U t) atTop (𝓝 (1 : ℂ))
      simpa only [div_self hV, Pi.div_def] using (tendsto_const_nhds (x := V)).div hU hV
  have hM := (hA.const_mul infinityUnit).mul_const infinityUnit
  rw [mul_one, infinityUnit_mul_self] at hM
  apply hM.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ), hQ.eventually (isOpen_slitPlane.mem_nhds hw)]
    with t ht hQt
  let z := spectralConeRay (t ^ 2) θ
  let k := branchQuarter ((t ^ 2 : ℝ) : ℂ)
  have ht₀ : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
  have hk : k ≠ 0 := branchQuarter_ne_zero (ofReal_ne_zero.mpr (sq_pos_of_pos ht).ne')
  have hUt : U t ≠ 0 := branchQuarter_ne_zero (slitPlane_ne_zero hQt)
  have hz : z = ((t ^ 2 : ℝ) : ℂ) * w := rfl
  have hz' : z + 2 * (a : ℂ) = ((t ^ 2 : ℝ) : ℂ) * Q t := by
    rw [hz]
    dsimp only [Q]
    push_cast
    field_simp [ht₀]
  have hOld : branchQuarter z = k * V := by
    rw [hz]
    exact branchQuarter_positive_square_mul ht (slitPlane_ne_zero hw)
  have hNew : branchQuarter (z + 2 * (a : ℂ)) = k * U t := by
    rw [hz']
    exact branchQuarter_positive_square_mul ht (slitPlane_ne_zero hQt)
  change infinityUnit * A t * infinityUnit = branchGaugeInv z * branchGauge (z + 2 * a)
  rw [branchGauge_comparison, hOld, hNew]
  congr 2
  ext i j
  fin_cases i <;> fin_cases j <;> simp [A]
  all_goals field_simp [hk, hV, hUt]

private lemma phaseDiagonal_add (w v : ℂ) :
    phaseDiagonal w * phaseDiagonal v = phaseDiagonal (w + v) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [phaseDiagonal, Matrix.mul_apply, Fin.sum_univ_two, Complex.exp_add, mul_comm]

/-- The bare original shifted frame has the identity normalization in
the actual unshifted Lax gauge and phase. -/
theorem tendsto_kapaevShiftedBareFrame_normalized (a : ℝ) {θ : ℝ}
    (hθ : θ ∈ Ioo (-Real.pi) Real.pi) :
    Tendsto (fun t : ℝ =>
      let z := spectralConeRay (t ^ 2) θ
      branchGaugeInv z * branchGauge (z + 2 * a) * phaseDiagonal (kapaevG a z) *
        phaseDiagonal (-infinityTheta (-6 * (a : ℂ) ^ 2) z)) atTop (𝓝 1) := by
  have h0 : phaseDiagonal 0 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [phaseDiagonal]
  have hPhase := (phaseDiagonal_hasDerivAt 0).continuousAt.tendsto.comp
    (kapaevG_sub_infinityTheta_spectralRay_tendsto a hθ)
  rw [h0] at hPhase
  have h := (tendsto_kapaevShiftedGauge_relative a hθ).mul hPhase
  rw [mul_one] at h
  apply h.congr
  intro t
  dsimp only [Function.comp_apply]
  rw [mul_assoc _ (phaseDiagonal _) (phaseDiagonal _), phaseDiagonal_add, sub_eq_add_neg]

end WP.Analysis.PainleveKapaevSaddleActual
