import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Half-line comparison for the conjugated funnel modes in Appendix K. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0

namespace WP.V5.Spectral.FunnelModes

open Set MeasureTheory Filter
open scoped Topology ComplexConjugate ENNReal

private theorem exists_small_halfLine_value
    (v : ℝ → ℂ) (a b ε : ℝ) (hab : a ≤ b) (hε : 0 < ε)
    (hL2 : IntegrableOn (fun r => ‖v r‖ ^ 2) (Ioi a)) :
    ∃ r > b, ‖v r‖ < ε := by
  by_contra h
  push Not at h
  have hv := hL2.mono_set (Ioi_subset_Ioi hab)
  have hfinite := (hasFiniteIntegral_iff_norm _).mp hv.hasFiniteIntegral
  have hlower : (∫⁻ r, ENNReal.ofReal (ε ^ 2) ∂volume.restrict (Ioi b)) ≤
      ∫⁻ r, ENNReal.ofReal ‖‖v r‖ ^ 2‖ ∂volume.restrict (Ioi b) := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with r hr
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hε.le (h r hr) _)
  rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ioi,
    ENNReal.mul_top ((ENNReal.ofReal_pos.mpr (sq_pos_of_pos hε)).ne')] at hlower
  exact (not_lt_of_ge hlower) hfinite

private lemma second_derivative_nonpos_at_local_maximum {f : ℝ → ℝ} {x : ℝ}
    (hf : Continuous f) (h : IsLocalMax f x) : deriv (deriv f) x ≤ 0 := by
  by_contra! hpos
  have hmin := isLocalMin_of_deriv_deriv_pos hpos h.deriv_eq_zero hf.continuousAt
  have hConst : f =ᶠ[𝓝 x] (fun _ => f x) := by
    filter_upwards [h, hmin] with y hy h'y
    exact le_antisymm hy h'y
  have hz := hConst.deriv.deriv_eq
  simp only [deriv_const', deriv_const] at hz
  exact hz.not_gt hpos

private lemma exponential_barrier_hasDeriv (k a C : ℝ) (x : ℝ) :
    HasDerivAt (fun y => C * Real.exp (-k * (y - a)))
      (-k * (C * Real.exp (-k * (x - a)))) x := by
  have hinner : HasDerivAt (fun y : ℝ => -k * (y - a)) (-k) x := by
    simpa only [id_eq, mul_one] using ((hasDerivAt_id x).sub_const a).const_mul (-k)
  have hout := ((Real.hasDerivAt_exp (-k * (x - a))).comp x hinner).const_mul C
  change HasDerivAt (fun y => C * Real.exp (-k * (y - a))) _ x at hout
  convert hout using 1
  ring

private theorem real_halfLine_barrier
    (f q : ℝ → ℝ) (r x C k ε : ℝ) (hxr : r ≤ x)
    (hC : 0 ≤ C) (hε : 0 < ε)
    (hf : Differentiable ℝ f) (hf' : Differentiable ℝ (deriv f))
    (hq : ∀ y ≥ r, k ^ 2 ≤ q y) (hqPos : ∀ y ≥ r, 0 < q y)
    (hODE : ∀ y ≥ r, deriv (deriv f) y = q y * f y)
    (hleft : f r ≤ C) (y : ℝ) (hy : x < y) (hright : f y ≤ ε) :
    f x ≤ C * Real.exp (-k * (x - r)) + ε := by
  let B : ℝ → ℝ := fun s => C * Real.exp (-k * (s - r))
  let w : ℝ → ℝ := fun s => f s - B s - ε
  have hB (s : ℝ) : HasDerivAt B (-k * B s) s := exponential_barrier_hasDeriv k r C s
  have hBc : Continuous B := continuous_iff_continuousAt.mpr (fun s => (hB s).continuousAt)
  have hw : Continuous w := (hf.continuous.sub hBc).sub continuous_const
  have hw' : deriv w = fun s => deriv f s - (-k * B s) := by
    funext s
    exact (((hf s).hasDerivAt.sub (hB s)).sub_const ε).deriv
  have hw'' (s : ℝ) : deriv (deriv w) s = deriv (deriv f) s - k ^ 2 * B s := by
    rw [hw']
    have h := ((hf' s).hasDerivAt.sub ((hB s).const_mul (-k))).deriv
    change deriv (fun x => deriv f x - (-k * B x)) s = _ at h
    rw [h]
    ring
  have h0 : w r ≤ 0 := by
    dsimp only [w, B]
    simp only [sub_self, mul_zero, Real.exp_zero, mul_one]
    linarith
  have hy0 : w y ≤ 0 := by
    have h := mul_nonneg hC (Real.exp_pos (-k * (y - r))).le
    change 0 ≤ B y at h
    change f y - B y - ε ≤ 0
    linarith
  by_contra! hbad
  have hx : x ∈ Icc r y := ⟨hxr, hy.le⟩
  obtain ⟨z, hz, hMax⟩ := (isCompact_Icc (a := r) (b := y)).exists_isMaxOn
    ⟨x, hx⟩ hw.continuousOn
  have hzpos : 0 < w z := by
    have hxpos : 0 < w x := by dsimp only [w, B]; linarith
    exact hxpos.trans_le (hMax hx)
  have hzr : r < z := lt_of_le_of_ne hz.1 (by intro h; rw [← h] at hzpos; linarith)
  have hzy : z < y := lt_of_le_of_ne hz.2 (by intro h; rw [h] at hzpos; linarith)
  have hLocal := hMax.isLocalMax (mem_of_superset (Ioo_mem_nhds hzr hzy) Ioo_subset_Icc_self)
  have hNonpos := second_derivative_nonpos_at_local_maximum hw hLocal
  rw [hw'', hODE z hzr.le] at hNonpos
  have hBnonneg : 0 ≤ B z := mul_nonneg hC (Real.exp_pos _).le
  have hfB : B z < f z := by change 0 < f z - B z - ε at hzpos; linarith
  have hStrict := mul_lt_mul_of_pos_left hfB (hqPos z hzr.le)
  have hWeak := mul_le_mul_of_nonneg_right (hq z hzr.le) hBnonneg
  linarith

private def phase_projection (z : ℂ) : ℂ →L[ℝ] ℝ :=
  Complex.reCLM.comp (ContinuousLinearMap.mul ℝ ℂ (conj z / (‖z‖ : ℂ)))

private lemma phase_projection_apply (z w : ℂ) :
    phase_projection z w = ((conj z / (‖z‖ : ℂ)) * w).re := rfl

private lemma phase_projection_self (z : ℂ) : phase_projection z z = ‖z‖ := by
  by_cases hz : z = 0
  · simp [hz, phase_projection_apply, norm_zero]
  have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  have hnC : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn
  rw [phase_projection_apply, div_mul_eq_mul_div, Complex.conj_mul', pow_two,
    mul_div_cancel_right₀ _ hnC, Complex.ofReal_re]

private lemma abs_phase_projection_le_norm (z w : ℂ) : |phase_projection z w| ≤ ‖w‖ := by
  by_cases hz : z = 0
  · simp [hz, phase_projection_apply]
  have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  calc
    _ ≤ ‖(conj z / (‖z‖ : ℂ)) * w‖ := Complex.abs_re_le_norm _
    _ = _ := by
      rw [norm_mul, norm_div, Complex.norm_conj, Complex.norm_real,
        Real.norm_of_nonneg (norm_nonneg z), div_self hn, one_mul]

private lemma deriv_projection (L : ℂ →L[ℝ] ℝ) (v : ℝ → ℂ)
    (hv : Differentiable ℝ v) : deriv (L ∘ v) = L ∘ deriv v := by
  funext x
  exact (L.hasFDerivAt.comp_hasDerivAt x (hv x).hasDerivAt).deriv

/-- The sharp coefficient-one half-line comparison for the actual conjugated
mode equation. L² gives a far endpoint of arbitrarily small amplitude. Real
projection along the phase at the target proves the modulus comparison even
when the mode is complex. -/
theorem halfLine_mode_exponential_decay_of_positive_potential (v : ℝ → ℂ) (q : ℝ → ℝ) (a k : ℝ)
    (hv : Differentiable ℝ v) (hv' : Differentiable ℝ (deriv v))
    (hq : ∀ s ≥ a, k ^ 2 ≤ q s) (hqPos : ∀ s ≥ a, 0 < q s)
    (hODE : ∀ s ≥ a, deriv (deriv v) s = q s • v s)
    (hL2 : IntegrableOn (fun r => ‖v r‖ ^ 2) (Ioi a)) :
    ∀ r ≥ a, ∀ x ≥ r, ‖v x‖ ≤ Real.exp (-k * (x - r)) * ‖v r‖ := by
  intro r hr x hxr
  let L := phase_projection (v x)
  let f := L ∘ v
  have hf : Differentiable ℝ f := L.differentiable.comp hv
  have hd : deriv f = L ∘ deriv v := deriv_projection L v hv
  have hf' : Differentiable ℝ (deriv f) := hd ▸ (L.differentiable.comp hv')
  have hEq (s : ℝ) (hs : r ≤ s) : deriv (deriv f) s = q s * f s := by
    rw [hd, deriv_projection L _ hv']
    simp only [Function.comp_apply, f, hODE s (hr.trans hs), map_smul, smul_eq_mul]
  have hx : f x = ‖v x‖ := phase_projection_self _
  have hfbound (s : ℝ) : f s ≤ ‖v s‖ :=
    (le_abs_self _).trans (abs_phase_projection_le_norm _ _)
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨y, hy, hSmall⟩ := exists_small_halfLine_value v a x ε (hr.trans hxr) hε hL2
  have he := real_halfLine_barrier f q r x ‖v r‖ k ε hxr (norm_nonneg _) hε
    hf hf' (fun s hs => hq s (hr.trans hs)) (fun s hs => hqPos s (hr.trans hs)) hEq
    (hfbound r) y hy ((hfbound y).trans hSmall.le)
  simpa only [hx, mul_comm ‖v r‖] using he

theorem halfLine_mode_exponential_decay (v : ℝ → ℂ) (q : ℝ → ℝ) (a k : ℝ)
    (hk : 0 < k)
    (hv : Differentiable ℝ v) (hv' : Differentiable ℝ (deriv v))
    (hq : ∀ s ≥ a, k ^ 2 ≤ q s) (hODE : ∀ s ≥ a, deriv (deriv v) s = q s • v s)
    (hL2 : IntegrableOn (fun r => ‖v r‖ ^ 2) (Ioi a)) :
    ∀ r ≥ a, ∀ x ≥ r, ‖v x‖ ≤ Real.exp (-k * (x - r)) * ‖v r‖ :=
  halfLine_mode_exponential_decay_of_positive_potential v q a k hv hv' hq
    (fun s hs => (sq_pos_of_pos hk).trans_le (hq s hs)) hODE hL2

/-- Any zero boundary value forces the whole remaining L² mode to vanish. -/
theorem halfLine_mode_zero_of_boundary (v : ℝ → ℂ) (q : ℝ → ℝ) (a k : ℝ)
    (hk : 0 < k)
    (hv : Differentiable ℝ v) (hv' : Differentiable ℝ (deriv v))
    (hq : ∀ s ≥ a, k ^ 2 ≤ q s) (hODE : ∀ s ≥ a, deriv (deriv v) s = q s • v s)
    (hL2 : IntegrableOn (fun r => ‖v r‖ ^ 2) (Ioi a)) {r : ℝ} (hr : a ≤ r)
    (hzero : v r = 0) :
    ∀ x ≥ r, v x = 0 := by
  intro x hx
  have h := halfLine_mode_exponential_decay v q a k hk hv hv' hq hODE hL2 r hr x hx
  rw [hzero, norm_zero, mul_zero] at h
  exact norm_eq_zero.mp (le_antisymm h (norm_nonneg _))

/-- For a bounded funnel potential the transformed derivative is square
integrable on the same half-line. The bound follows from two mean value
estimates over a unit interval and the sharp modulus comparison. -/
theorem halfLine_mode_derivative_energy (v : ℝ → ℂ) (q : ℝ → ℝ) (a k Q : ℝ)
    (hk : 0 < k) (hQ : 0 ≤ Q)
    (hv : Differentiable ℝ v) (hv' : Differentiable ℝ (deriv v))
    (hq : ∀ s ≥ a, k ^ 2 ≤ q s ∧ q s ≤ Q)
    (hODE : ∀ s ≥ a, deriv (deriv v) s = q s • v s)
    (hL2 : IntegrableOn (fun r => ‖v r‖ ^ 2) (Ioi a)) :
    IntegrableOn (fun r => ‖deriv v r‖ ^ 2) (Ioi a) := by
  have hDecay := halfLine_mode_exponential_decay v q a k hk hv hv'
    (fun s hs => (hq s hs).1) hODE hL2
  have hDerivBound (x : ℝ) (hx : a ≤ x) : ‖deriv v x‖ ≤ (2 + Q) * ‖v x‖ := by
    have hNorm (y : ℝ) (hy : x ≤ y) : ‖v y‖ ≤ ‖v x‖ := by
      have hExp : Real.exp (-k * (y - x)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      exact (hDecay x hx y hy).trans (by simpa using mul_le_mul_of_nonneg_right hExp (norm_nonneg (v x)))
    let L := phase_projection (deriv v x)
    let f := L ∘ v
    have hf : Differentiable ℝ f := L.differentiable.comp hv
    have hdf : deriv f = L ∘ deriv v := deriv_projection L v hv
    have hPhase (y : ℝ) : |f y| ≤ ‖v y‖ := abs_phase_projection_le_norm _ _
    have hx1 : x < x + 1 := by linarith
    obtain ⟨y, hy, hM⟩ := exists_deriv_eq_slope f hx1 hf.continuous.continuousOn hf.differentiableOn
    have hSlope : deriv f y ≤ 2 * ‖v x‖ := by
      have he : x + 1 - x = 1 := by ring
      rw [hM, he, div_one]
      have hL := (le_abs_self (f (x + 1))).trans ((hPhase (x + 1)).trans (hNorm _ hx1.le))
      have hR := (neg_le_abs (f x)).trans (hPhase x)
      linarith
    have hDiff : ‖deriv v y - deriv v x‖ ≤ (Q * ‖v x‖) * (y - x) := by
      apply norm_image_sub_le_of_norm_deriv_le_segment'
        (a := x) (b := x + 1) (f := deriv v) (f' := deriv (deriv v))
        (fun w _ => (hv' w).hasDerivAt.hasDerivWithinAt) _ y ⟨hy.1.le, hy.2.le⟩
      intro w hw
      rw [hODE w (hx.trans hw.1), norm_smul, Real.norm_of_nonneg ((sq_nonneg k).trans (hq w (hx.trans hw.1)).1)]
      exact mul_le_mul (hq w (hx.trans hw.1)).2 (hNorm w hw.1) (norm_nonneg _) hQ
    have hDelta : deriv f x - deriv f y ≤ Q * ‖v x‖ := by
      rw [hdf, Function.comp_apply, Function.comp_apply, ← map_sub]
      have hp : L (deriv v x - deriv v y) ≤ ‖deriv v x - deriv v y‖ :=
        (le_abs_self _).trans (abs_phase_projection_le_norm _ _)
      rw [norm_sub_rev] at hp
      exact hp.trans (hDiff.trans (by
        have he : y - x ≤ 1 := by linarith [hy.2]
        simpa using mul_le_mul_of_nonneg_left he (mul_nonneg hQ (norm_nonneg (v x)))))
    have hSelf : deriv f x = ‖deriv v x‖ := by
      rw [hdf]
      exact phase_projection_self _
    linarith
  apply Integrable.mono' (hL2.const_mul ((2 + Q) ^ 2))
    ((hv'.continuous.norm.pow 2).aestronglyMeasurable)
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with r hr
  change ‖‖deriv v r‖ ^ 2‖ ≤ (2 + Q) ^ 2 * ‖v r‖ ^ 2
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (hDerivBound r hr.le) 2

end WP.V5.Spectral.FunnelModes
