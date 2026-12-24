import Papers.WP.Proof.Analysis.Painleve.CCH.ActualEntranceInitialDefect

/-! The fixed actual multiplier fixes the entrance center. The limiting
profile has a genuine pole-free fixed complex disk and integrable tails. -/
noncomputable section
namespace WP.Analysis.PainleveLogEntrance
open Set Filter Complex Metric MeasureTheory
open PainleveActualEntry PainleveOrderedJumpActual PainleveBorel
open scoped Topology

def entryTargetPhase : ℂ := 6 * (-1 + (Real.sqrt 3 : ℂ) * I)
def entryCenter : ℂ :=
  log (nativeStokesMultiplier * exp ((Real.pi : ℂ) * I / 4) / entryTargetPhase)
def windowPhase (w : ℂ) : ℂ := entryTargetPhase * exp (entryCenter - w)
def windowProfile (w : ℂ) : ℂ := entranceProfile (windowPhase w)
def windowProfileJet (w : ℂ) : ℂ := -windowPhase w * entranceProfileD1 (windowPhase w)

def windowPoint (n : ℕ) (w : ℂ) : ℂ :=
  -((2 * Real.pi * (n : ℝ) : ℝ) : ℂ) * I -
    ((Real.log (2 * Real.pi * (n : ℝ)) / 2 : ℝ) : ℂ) + w

lemma entryTargetPhase_re : entryTargetPhase.re = -6 := by simp [entryTargetPhase]

lemma entryTargetPhase_ne_zero : entryTargetPhase ≠ 0 := by
  intro h
  have hh := congrArg Complex.re h
  rw [entryTargetPhase_re] at hh
  norm_num at hh

lemma entryTargetPhase_norm : ‖entryTargetPhase‖ = 12 := by
  have hs : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hh : ‖entryTargetPhase‖ ^ 2 = 144 := by
    rw [Complex.sq_norm]
    simp only [Complex.normSq_apply, entryTargetPhase_re]
    have hi : entryTargetPhase.im = 6 * Real.sqrt 3 := by simp [entryTargetPhase]
    rw [hi]
    nlinarith
  nlinarith [norm_nonneg entryTargetPhase]

lemma entryCenter_exp :
    exp entryCenter =
      nativeStokesMultiplier * exp ((Real.pi : ℂ) * I / 4) / entryTargetPhase :=
  Complex.exp_log (div_ne_zero
    (mul_ne_zero nativeStokesMultiplier_ne_zero (Complex.exp_ne_zero _)) entryTargetPhase_ne_zero)

lemma windowPhase_at_center : windowPhase entryCenter = entryTargetPhase := by
  simp [windowPhase]

lemma windowPhase_original (w : ℂ) :
    windowPhase w = nativeStokesMultiplier * exp ((Real.pi : ℂ) * I / 4) * exp (-w) := by
  rw [windowPhase, exp_sub, entryCenter_exp, exp_neg]
  field_simp [entryTargetPhase_ne_zero]

lemma windowPhase_hasDerivAt (w : ℂ) : HasDerivAt windowPhase (-windowPhase w) w := by
  have hd := ((hasDerivAt_const w entryCenter).sub (hasDerivAt_id w)).cexp
  convert hd.const_mul entryTargetPhase using 1
  · rfl
  · simp [windowPhase]

lemma profile_denominator_lower {ξ : ℂ} (hξ : ξ.re ≤ 0) : 12 ≤ ‖ξ - 12‖ := by
  have h := Complex.re_le_norm (12 - ξ)
  have hh : 12 - ξ.re ≤ ‖12 - ξ‖ := by simpa using h
  rw [norm_sub_rev] at hh
  linarith

lemma phase_ne_twelve_of_re {ξ : ℂ} (hξ : ξ.re ≤ 0) : ξ ≠ 12 := by
  intro h
  rw [h] at hξ
  norm_num at hξ

lemma entranceProfile_norm_le {ξ : ℂ} (hξ : ξ.re ≤ 0) :
    ‖entranceProfile ξ‖ ≤ ‖ξ‖ := by
  have hn := profile_denominator_lower hξ
  have hd : 0 < ‖ξ - 12‖ ^ 2 := by positivity
  rw [entranceProfile, norm_div, norm_mul, Complex.norm_ofNat, norm_pow]
  apply (div_le_iff₀ hd).mpr
  have hsq : 144 ≤ ‖ξ - 12‖ ^ 2 := by nlinarith
  nlinarith [mul_nonneg (norm_nonneg ξ) (sub_nonneg.mpr hsq)]

lemma entranceProfileD1_norm_le {ξ : ℂ} (hξ : ξ.re ≤ 0) (hb : ‖ξ‖ ≤ 32) :
    ‖entranceProfileD1 ξ‖ ≤ 4 := by
  have hn := profile_denominator_lower hξ
  have hd : 0 < ‖ξ - 12‖ ^ 3 := by positivity
  have hp : (12 : ℝ) ^ 3 ≤ ‖ξ - 12‖ ^ 3 := pow_le_pow_left₀ (by norm_num) hn 3
  rw [entranceProfileD1, norm_div, norm_mul, norm_neg, Complex.norm_ofNat, norm_pow]
  apply (div_le_iff₀ hd).mpr
  have hv : ‖ξ + 12‖ ≤ 44 := by
    have h := norm_add_le ξ (12 : ℂ)
    norm_num at h
    linarith
  nlinarith

lemma entranceProfileD2_norm_le {ξ : ℂ} (hξ : ξ.re ≤ 0) (hb : ‖ξ‖ ≤ 32) :
    ‖entranceProfileD2 ξ‖ ≤ 1 := by
  have hn := profile_denominator_lower hξ
  have hd : 0 < ‖ξ - 12‖ ^ 4 := by positivity
  have hp : (12 : ℝ) ^ 4 ≤ ‖ξ - 12‖ ^ 4 := pow_le_pow_left₀ (by norm_num) hn 4
  rw [entranceProfileD2, norm_div, norm_mul, Complex.norm_ofNat, norm_pow]
  apply (div_le_iff₀ hd).mpr
  have hv : ‖ξ + 24‖ ≤ 56 := by
    have h := norm_add_le ξ (24 : ℂ)
    norm_num at h
    linarith
  nlinarith

/-- The actual center, not an arbitrary shifted profile, has a fixed
closed disk whose limiting phase stays in the left half-plane. -/
theorem actual_center_profile_disk :
    ∃ δ : ℝ, 0 < δ ∧ ∀ w ∈ closedBall entryCenter δ,
      (windowPhase w).re ≤ -3 ∧ ‖windowPhase w‖ ≤ 24 := by
  have hc : Continuous windowPhase := by unfold windowPhase; fun_prop
  obtain ⟨d, hd, hb⟩ := Metric.continuousAt_iff.mp hc.continuousAt 1 (by norm_num)
  refine ⟨d / 2, by positivity, ?_⟩
  intro w hw
  have hh := hb (show dist w entryCenter < d from
    (mem_closedBall.mp hw).trans_lt (by linarith))
  rw [windowPhase_at_center, dist_eq_norm] at hh
  have hr := Complex.re_le_norm (windowPhase w - entryTargetPhase)
  simp only [Complex.sub_re, entryTargetPhase_re] at hr
  have hn := norm_add_le (windowPhase w - entryTargetPhase) entryTargetPhase
  rw [sub_add_cancel, entryTargetPhase_norm] at hn
  constructor <;> linarith

lemma windowProfile_hasDerivAt {w : ℂ} (hw : (windowPhase w).re ≤ 0) :
    HasDerivAt windowProfile (windowProfileJet w) w := by
  convert (entranceProfile_hasDerivAt (phase_ne_twelve_of_re hw)).comp w
    (windowPhase_hasDerivAt w) using 1
  · rfl
  · unfold windowProfileJet
    ring

lemma profile_horizontal_decay {θ : ℂ} (hθ : θ.re ≤ 0) (hb : ‖θ‖ ≤ 32)
    {r : ℝ} (hr : 0 ≤ r) :
    ‖entranceProfile (θ * exp (-(r : ℂ)))‖ ≤ 32 * Real.exp (-r) ∧
      ‖-(θ * exp (-(r : ℂ))) * entranceProfileD1 (θ * exp (-(r : ℂ)))‖ ≤
        128 * Real.exp (-r) := by
  have he : exp (-(r : ℂ)) = (Real.exp (-r) : ℂ) := by
    rw [← Complex.ofReal_neg, Complex.ofReal_exp]
  have hphase : (θ * exp (-(r : ℂ))).re ≤ 0 := by
    rw [he]
    simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] using
      mul_nonpos_of_nonpos_of_nonneg hθ (Real.exp_pos (-r)).le
  have hnorm : ‖θ * exp (-(r : ℂ))‖ = ‖θ‖ * Real.exp (-r) := by
    rw [he, norm_mul, Complex.norm_of_nonneg (Real.exp_pos (-r)).le]
  have hexp : Real.exp (-r) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hsmall : ‖θ * exp (-(r : ℂ))‖ ≤ 32 := by
    rw [hnorm]
    nlinarith [norm_nonneg θ]
  constructor
  · exact (entranceProfile_norm_le hphase).trans
      (by rw [hnorm]; gcongr)
  · rw [norm_mul, norm_neg]
    have hd := entranceProfileD1_norm_le hphase hsmall
    rw [hnorm]
    calc
      _ ≤ (32 * Real.exp (-r)) * 4 := by gcongr
      _ = _ := by ring

/-- Profile mass along every finite horizontal tail is bounded independently
of its length; this is the usable variable-coefficient budget. -/
theorem profile_horizontal_mass {θ : ℂ} (hθ : θ.re ≤ 0) (hb : ‖θ‖ ≤ 32)
    {L : ℝ} (hL : 0 ≤ L) :
    (∫ r : ℝ in (0 : ℝ)..L, ‖entranceProfile (θ * exp (-(r : ℂ)))‖) ≤ 32 := by
  have hp (r : ℝ) : (θ * exp (-(r : ℂ))).re ≤ 0 := by
    rw [show exp (-(r : ℂ)) = (Real.exp (-r) : ℂ) by
      rw [← Complex.ofReal_neg, Complex.ofReal_exp]]
    simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] using
      mul_nonpos_of_nonpos_of_nonneg hθ (Real.exp_pos (-r)).le
  have hu : Continuous (fun r : ℝ => θ * exp (-(r : ℂ))) := by fun_prop
  have hc : Continuous (fun r : ℝ => entranceProfile (θ * exp (-(r : ℂ)))) := by
    apply continuous_iff_continuousAt.mpr
    intro r
    exact ContinuousAt.comp (f := fun r : ℝ => θ * exp (-(r : ℂ)))
      (g := entranceProfile)
      (entranceProfile_hasDerivAt (phase_ne_twelve_of_re (hp r))).continuousAt hu.continuousAt
  have hd (r : ℝ) : HasDerivAt (fun r : ℝ => -32 * Real.exp (-r))
      (32 * Real.exp (-r)) r := by
    convert (((hasDerivAt_id r).neg.exp).const_mul (-32)) using 1 <;>
      simp only [Pi.neg_apply, id_eq]
    ring
  have hec : Continuous (fun r : ℝ => 32 * Real.exp (-r)) := by fun_prop
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := L)
    (fun r _ => hd r) (hec.intervalIntegrable 0 L)
  have hm := intervalIntegral.integral_mono_on (μ := volume) hL (hc.norm.intervalIntegrable 0 L)
    (hec.intervalIntegrable 0 L) (fun r hr => (profile_horizontal_decay hθ hb hr.1).1)
  rw [hi] at hm
  simp only [neg_zero, Real.exp_zero, mul_one] at hm
  linarith [Real.exp_pos (-L)]

end WP.Analysis.PainleveLogEntrance
