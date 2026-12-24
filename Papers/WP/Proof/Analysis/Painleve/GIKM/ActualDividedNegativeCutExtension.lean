import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevDividedSaddleJump
import Papers.WP.Proof.Analysis.Painleve.GIKM.AnalyticContourJumpCancellation

/-! Analytic extension of the actual divided frame through its negative real cut. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex Filter Matrix Set PainleveKapaevActual PainleveVerticalActual PainleveInfinityActual
open scoped Topology Matrix.Norms.Elementwise

private def continueCutQuarter (upper : Bool) (u : ℂ) : ℂ :=
  exp ((if upper then (Real.pi : ℂ) else -(Real.pi : ℂ)) * I / 4) * branchQuarter (-u)

private lemma branchQuarter_eq_continueCutQuarter {upper : Bool} {u : ℂ}
    (hi : if upper then 0 < u.im else u.im < 0) :
    branchQuarter u = continueCutQuarter upper u := by
  have hIm : u.im ≠ 0 := by
    cases upper
    · exact ne_of_lt hi
    · exact ne_of_gt hi
  have hn : u ≠ 0 := by intro hu; exact hIm (by rw [hu, zero_im])
  have hLog : log u = log (-u) + (if upper then (Real.pi : ℂ) else -(Real.pi : ℂ)) * I := by
    cases upper
    · have hi' : u.im < 0 := hi
      rw [Complex.log, Complex.log, norm_neg, arg_neg_eq_arg_add_pi_of_im_neg hi']
      push_cast
      simp
      ring
    · have hi' : 0 < u.im := hi
      rw [Complex.log, Complex.log, norm_neg, arg_neg_eq_arg_sub_pi_of_im_pos hi']
      push_cast
      simp
      ring
  rw [continueCutQuarter, branchQuarter, branchQuarter,
    cpow_def_of_ne_zero hn, cpow_def_of_ne_zero (neg_ne_zero.mpr hn), hLog]
  rw [add_mul, exp_add, mul_comm]
  congr 2
  ring

private def negativeCutBareFrame (a : ℝ) (upper : Bool) (z : ℂ) : Mat2 :=
  let Q := continueCutQuarter upper (z + 2 * (a : ℂ))
  (!![Q, 0; 0, Q⁻¹] : Mat2) * infinityUnit *
    phaseDiagonal ((4 / 5 : ℂ) * (Q ^ 2) ^ 5 - 4 * (a : ℂ) * (Q ^ 2) ^ 3)

private lemma negativeCutBareFrame_eq {a : ℝ} {upper : Bool} {z : ℂ}
    (hz : if upper then 0 < z.im else z.im < 0) :
    negativeCutBareFrame a upper z = kapaevFiveComponentBareFrame a z := by
  have hShift : if upper then 0 < (z + 2 * (a : ℂ)).im else (z + 2 * (a : ℂ)).im < 0 := by
    simpa [Complex.add_im, Complex.mul_im] using hz
  unfold negativeCutBareFrame
  rw [← branchQuarter_eq_continueCutQuarter hShift]
  dsimp only
  rw [branchQuarter_sq,
    kapaevFiveComponentBareFrame, branchGauge, kapaevG_root_form]

private lemma negativeCutBareFrame_analyticAt {a : ℝ} (upper : Bool) {z : ℂ}
    (hz : z.re < -2 * a) : AnalyticAt ℂ (negativeCutBareFrame a upper) z := by
  let u (w : ℂ) := -(w + 2 * (a : ℂ))
  let Q (w : ℂ) := continueCutQuarter upper (w + 2 * (a : ℂ))
  have hU : u z ∈ slitPlane := by
    left
    dsimp [u]
    simp [Complex.mul_re]
    linarith
  have hA : AnalyticAt ℂ u z := by dsimp [u]; fun_prop
  have hQ : AnalyticAt ℂ Q z := by
    exact analyticAt_const.mul (hA.cpow analyticAt_const hU)
  have hNZ : Q z ≠ 0 :=
    mul_ne_zero (exp_ne_zero _) (branchQuarter_ne_zero (slitPlane_ne_zero hU))
  have hD : AnalyticAt ℂ (fun w => (!![Q w, 0; 0, (Q w)⁻¹] : Mat2)) z := by
    refine AnalyticAt.pi fun i => AnalyticAt.pi fun j => ?_
    fin_cases i <;> fin_cases j
    · exact hQ
    · exact analyticAt_const
    · exact analyticAt_const
    · exact hQ.inv hNZ
  have hG : AnalyticAt ℂ (fun w => (4 / 5 : ℂ) * (Q w ^ 2) ^ 5 -
      4 * (a : ℂ) * (Q w ^ 2) ^ 3) z :=
    (analyticAt_const.mul ((hQ.pow 2).pow 5)).sub (analyticAt_const.mul ((hQ.pow 2).pow 3))
  apply analyticAt_mat2_mul (analyticAt_mat2_mul hD analyticAt_const)
  refine AnalyticAt.pi fun i => AnalyticAt.pi fun j => ?_
  fin_cases i <;> fin_cases j
  · exact hG.cexp
  · exact analyticAt_const
  · exact analyticAt_const
  · exact hG.neg.cexp

private def negativeCutActualBranch (a : ℝ) (x : ℂ) (upper : Bool) (z : ℂ) : Mat2 :=
  upperStokes (actualKapaevH 0 x - 4 * (a : ℂ) ^ 3) *
    actualCyclicUpperFrame (if upper then -2 else 3) x z *
      -(negativeCutBareFrame a upper z).adjugate

private lemma negativeCutActualBranch_analyticAt {a : ℝ} {x : ℂ}
    (hx : x ∈ actualKapaevRegularSet 0) (upper : Bool) {z : ℂ} (hz : z.re < -2 * a) :
    AnalyticAt ℂ (negativeCutActualBranch a x upper) z := by
  have hA : Differentiable ℂ (actualCyclicUpperFrame (if upper then -2 else 3) x) :=
    fun w => (actualCyclicUpperFrame_hasDerivAt _ hx w).differentiableAt
  exact analyticAt_mat2_mul
    (analyticAt_mat2_mul analyticAt_const (hA.differentiableOn.analyticOnNhd isOpen_univ z trivial))
    (analyticAt_mat2_adjugate (negativeCutBareFrame_analyticAt upper hz)).neg

/-- The original bare-frame quotient has an analytic germ on either lift
of the negative cut, for each fixed entire Lax frame. -/
theorem exists_analytic_actualDividedSaddleBranch_on_cut {a : ℝ} {x p : ℂ}
    (hx : x ∈ actualKapaevRegularSet 0) (hp : p.re < -2 * a) (m : ℤ) (upper : Bool) :
    ∃ B : ℂ → Mat2, AnalyticAt ℂ B p ∧ ∀ z : ℂ,
      (if upper then 0 < z.im else z.im < 0) → B z = actualDividedSaddleBranch a x m z := by
  let B (z : ℂ) := upperStokes (actualKapaevH 0 x - 4 * (a : ℂ) ^ 3) *
    actualCyclicUpperFrame m x z * -(negativeCutBareFrame a upper z).adjugate
  have hA : Differentiable ℂ (actualCyclicUpperFrame m x) :=
    fun w => (actualCyclicUpperFrame_hasDerivAt m hx w).differentiableAt
  refine ⟨B, analyticAt_mat2_mul
    (analyticAt_mat2_mul analyticAt_const (hA.differentiableOn.analyticOnNhd isOpen_univ p trivial))
    (analyticAt_mat2_adjugate (negativeCutBareFrame_analyticAt upper hp)).neg, ?_⟩
  intro z hz
  dsimp only [B, actualDividedSaddleBranch]
  rw [negativeCutBareFrame_eq hz]

private lemma eventually_negativeCutActualBranches {a ρ : ℝ} (h : KapaevMixedContourScale a ρ)
    (x : ℂ) {t : ℝ} (ht : t < -2 * a - a * ρ) :
    ∀ᶠ z in 𝓝 (t : ℂ),
      (0 < z.im → actualKapaevDeformedCorrection a ρ x z = negativeCutActualBranch a x true z) ∧
      (z.im < 0 → actualKapaevDeformedCorrection a ρ x z =
        negativeCutActualBranch a x false z) := by
  have ha := h.positiveScale
  have hρ := mul_pos ha h.positiveRadius
  have hRe : (t : ℂ).re < a := by rw [ofReal_re]; linarith only [ht, ha, hρ]
  let U (z : ℂ) := Real.sqrt 3 * (z.re + 2 * a) + z.im
  let L (z : ℂ) := Real.sqrt 3 * (z.re + 2 * a) - z.im
  have hUpC : Continuous U := by dsimp [U]; fun_prop
  have hLowC : Continuous L := by dsimp [L]; fun_prop
  have hb : Real.sqrt 3 * (t + 2 * a) < 0 :=
    mul_neg_of_pos_of_neg (Real.sqrt_pos.mpr (by norm_num)) (by linarith only [ht, hρ])
  have hU : U (t : ℂ) < 0 := by simpa [U] using hb
  have hL : L (t : ℂ) < 0 := by simpa [L] using hb
  have hu : a * ρ < ‖(t : ℂ) + 2 * (a : ℂ)‖ := by
    have hneg : t + 2 * a < 0 := by linarith only [ht, hρ]
    rw [show (t : ℂ) + 2 * (a : ℂ) = ((t + 2 * a : ℝ) : ℂ) by push_cast; rfl,
      norm_real, Real.norm_eq_abs, abs_of_neg hneg]
    linarith only [ht]
  have hRad : Continuous (fun z : ℂ => ‖z + 2 * (a : ℂ)‖) :=
    (continuous_id.add continuous_const).norm
  filter_upwards [continuous_re.continuousAt.eventually_lt_const hRe,
    hUpC.continuousAt.eventually_lt_const hU, hLowC.continuousAt.eventually_lt_const hL,
    hRad.continuousAt.eventually_const_lt hu] with z hZ hZup hZlow hZR
  have hM : z ∈ saddleMinusSide a :=
    fun q _ => hZ.trans_le (saddleContour_re_lower ha q)
  constructor
  · intro hi
    have hSec : z ∈ kapaevDeformedSpectralSector a 2 := ⟨hM, hi, hZup⟩
    rw [actualKapaevDeformedCorrection, negativeCutActualBranch,
      kapaevFiveComponentParametrix_eq_bare hZR.le,
      actualDeformedSpectralFrame_eq ha x hSec, negativeCutBareFrame_eq (upper := true) hi]
    rfl
  · intro hi
    have hSec : z ∈ kapaevDeformedSpectralSector a 3 := ⟨hM, hi, hZlow⟩
    rw [actualKapaevDeformedCorrection, negativeCutActualBranch,
      kapaevFiveComponentParametrix_eq_bare hZR.le,
      actualDeformedSpectralFrame_eq ha x hSec, negativeCutBareFrame_eq (upper := false) hi]
    rfl

private lemma negativeCut_offset_tendsto (t : ℝ) (b : ℂ) :
    Tendsto (fun e : ℝ => (t : ℂ) + (e : ℂ) * b) (𝓝[>] (0 : ℝ)) (𝓝 (t : ℂ)) := by
  have h : ContinuousAt (fun e : ℝ => (t : ℂ) + (e : ℂ) * b) 0 := by fun_prop
  simpa only [ofReal_zero, zero_mul, add_zero] using h.tendsto.mono_left nhdsWithin_le_nhds

private lemma negativeCutActualBranches_eq {a ρ : ℝ} (h : KapaevMixedContourScale a ρ)
    {x : ℂ} (hx : x ∈ actualKapaevRegularSet 0) (hZero : actualCyclicStokesJump 0 x = 1)
    {t : ℝ} (ht : t < -2 * a - a * ρ) :
    negativeCutActualBranch a x true (t : ℂ) = negativeCutActualBranch a x false (t : ℂ) := by
  have ha := h.positiveScale
  have hRadius := mul_pos ha h.positiveRadius
  have hLeft : (t : ℂ).re < -2 * a := by rw [ofReal_re]; linarith only [ht, hRadius]
  have hBoth := eventually_negativeCutActualBranches h x ht
  have hT := negativeCut_offset_tendsto t I
  have hB := negativeCut_offset_tendsto t (-I)
  obtain ⟨M, hU, hL⟩ := actualKapaevDeformedCorrection_negativeCut_traces_eq h hx hZero ht
  have hUpper : Tendsto (fun e : ℝ => actualKapaevDeformedCorrection a ρ x ((t : ℂ) + e * I))
      (𝓝[>] 0) (𝓝 (negativeCutActualBranch a x true (t : ℂ))) := by
    apply ((negativeCutActualBranch_analyticAt hx true hLeft).continuousAt.tendsto.comp hT).congr'
    filter_upwards [hT.eventually hBoth, self_mem_nhdsWithin] with e he hE
    have hp : 0 < (((t : ℂ) + (e : ℂ) * I) : ℂ).im := by simpa using hE
    exact (he.1 hp).symm
  have hLower : Tendsto (fun e : ℝ => actualKapaevDeformedCorrection a ρ x ((t : ℂ) + e * (-I)))
      (𝓝[>] 0) (𝓝 (negativeCutActualBranch a x false (t : ℂ))) := by
    apply ((negativeCutActualBranch_analyticAt hx false hLeft).continuousAt.tendsto.comp hB).congr'
    filter_upwards [hB.eventually hBoth, self_mem_nhdsWithin] with e he hE
    have hm : (((t : ℂ) + (e : ℂ) * (-I)) : ℂ).im < 0 := by
      have hp : 0 < e := hE
      simpa [Complex.add_im, Complex.mul_im, Complex.neg_im, Complex.neg_re] using
        neg_lt_zero.mpr hp
    exact (he.2 hm).symm
  exact (tendsto_nhds_unique hUpper hU).trans (tendsto_nhds_unique hL hLower)

/-- The original divided matrix extends through the negative cut outside the circle. -/
theorem exists_actualKapaevDeformedCorrection_negativeCut_germ {a ρ : ℝ}
    (h : KapaevMixedContourScale a ρ) {x : ℂ} (hx : x ∈ actualKapaevRegularSet 0)
    (hZero : actualCyclicStokesJump 0 x = 1) {t : ℝ} (ht : t < -2 * a - a * ρ) :
    ∃ A : ℂ → Mat2, AnalyticAt ℂ A (t : ℂ) ∧
      ∀ᶠ z in 𝓝 (t : ℂ), z.im ≠ 0 → actualKapaevDeformedCorrection a ρ x z = A z := by
  have hRadius := mul_pos h.positiveScale h.positiveRadius
  have hLeft : (t : ℂ).re < -2 * a := by rw [ofReal_re]; linarith only [ht, hRadius]
  have hU := negativeCutActualBranch_analyticAt hx true hLeft
  have hL := negativeCutActualBranch_analyticAt hx false hLeft
  have he : negativeCutActualBranch a x true =ᶠ[𝓝 (t : ℂ)] negativeCutActualBranch a x false := by
    apply analytic_germs_eq_of_real_trace hU hL
    have htN : ∀ᶠ s in 𝓝 t, s < -2 * a - a * ρ := Iio_mem_nhds ht
    exact htN.mono fun _ hT => negativeCutActualBranches_eq h hx hZero hT
  refine ⟨negativeCutActualBranch a x true, hU, ?_⟩
  filter_upwards [he, eventually_negativeCutActualBranches h x ht] with z hz hs hIm
  rcases lt_or_gt_of_ne hIm with hn | hp
  · exact (hs.2 hn).trans hz.symm
  · exact hs.1 hp

end WP.Analysis.PainleveKapaevSaddleActual
