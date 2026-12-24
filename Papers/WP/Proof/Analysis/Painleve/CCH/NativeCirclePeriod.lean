import Papers.WP.Proof.Analysis.Painleve.CCH.NativeCircleClosedLift

/-! A genuine closed path on the finite smooth locus of the actual
Weierstrass fiber, and its actual pullback periods. These are independent
circle periods; no identification with the paper's original J or Jhat is claimed. -/
noncomputable section
namespace WP.Analysis.PainleveNativeCircle
open Complex Set Filter MeasureTheory PainleveNativeElliptic
open scoped Topology

/-- Three genuine real roots at the reference energy, in disjoint intervals.
This does not identify a global analytic root labeling or the paper's cycle basis. -/
theorem circleReference_real_roots : ∃ a b c : ℝ,
    a ∈ Ioo (-3) (-2) ∧ b ∈ Ioo (-1) 0 ∧ c ∈ Ioo 0 1 ∧
      nativeCubic (a : ℂ) circleReference = 0 ∧
      nativeCubic (b : ℂ) circleReference = 0 ∧
      nativeCubic (c : ℂ) circleReference = 0 := by
  let f : ℝ → ℝ := fun x => x ^ 3 / 3 + x ^ 2 - 1 / 12
  have hc : Continuous f := by dsimp [f]; fun_prop
  obtain ⟨a,ha,hfa⟩ := intermediate_value_Ioo (by norm_num : (-3 : ℝ) ≤ -2)
    hc.continuousOn (show (0 : ℝ) ∈ Ioo (f (-3)) (f (-2)) by norm_num [f])
  obtain ⟨b,hb,hfb⟩ := intermediate_value_Ioo' (by norm_num : (-1 : ℝ) ≤ 0)
    hc.continuousOn (show (0 : ℝ) ∈ Ioo (f 0) (f (-1)) by norm_num [f])
  obtain ⟨c,hc',hfc⟩ := intermediate_value_Ioo (by norm_num : (0 : ℝ) ≤ 1)
    hc.continuousOn (show (0 : ℝ) ∈ Ioo (f 0) (f 1) by norm_num [f])
  have hfC (x : ℝ) : nativeCubic (x : ℂ) circleReference = (f x : ℂ) := by
    dsimp only [nativeCubic,circleReference,f]
    push_cast
    ring
  exact ⟨a,b,c,ha,hb,hc',by rw [hfC,hfa,ofReal_zero],
    by rw [hfC,hfb,ofReal_zero],by rw [hfC,hfc,ofReal_zero]⟩

/-- The finite smooth locus of the same actual Mathlib Weierstrass curve. -/
def circleFiber (s : ℂ) := {p : ℂ × ℂ | (nativeWeierstrass s).toAffine.Nonsingular p.1 p.2}

def circleLiftPoint (s : ℂ) (hs : s ∈ circleParameterDomain) (t : ℝ) : circleFiber s :=
  ⟨(circleCoordinate (t : ℂ), ((Real.sqrt 3 : ℝ) : ℂ) * circleLiftRoot s (t : ℂ)),
    circleLiftRoot_nonsingular hs t⟩

lemma circleCoordinate_real_continuous : Continuous (fun t : ℝ => circleCoordinate (t : ℂ)) :=
  continuous_iff_continuousAt.mpr fun t =>
    (circleCoordinate_hasDerivAt (t : ℂ)).comp_ofReal.continuousAt

lemma circleVelocity_real_continuous : Continuous (fun t : ℝ => circleVelocity (t : ℂ)) := by
  unfold circleVelocity circlePhase
  fun_prop

lemma circleLiftPoint_continuous (s : ℂ) (hs : s ∈ circleParameterDomain) :
    Continuous (circleLiftPoint s hs) := by
  apply Continuous.subtype_mk
  exact circleCoordinate_real_continuous.prodMk
    (continuous_const.mul (circleLiftRoot_real_continuous hs))

lemma circleLiftPoint_closed (s : ℂ) (hs : s ∈ circleParameterDomain) :
    circleLiftPoint s hs 1 = circleLiftPoint s hs 0 := by
  apply Subtype.ext
  apply Prod.ext
  · exact circleCoordinate_one.trans circleCoordinate_zero.symm
  · change ((Real.sqrt 3 : ℝ) : ℂ) * circleLiftRoot s (1 : ℂ) =
      ((Real.sqrt 3 : ℝ) : ℂ) * circleLiftRoot s (0 : ℂ)
    rw [show circleLiftRoot s (1 : ℂ) = circleLiftRoot s 0 by
      simpa only [zero_add] using circleLiftRoot_periodic s 0]

/-- Actual closed cycle, with its endpoints proved rather than assumed. -/
def nativeCircleCycle (s : ℂ) (hs : s ∈ circleParameterDomain) :
    Path (circleLiftPoint s hs 0) (circleLiftPoint s hs 0) :=
  Path.ofLine (circleLiftPoint_continuous s hs).continuousOn rfl (circleLiftPoint_closed s hs)

lemma nativeCircleCycle_coordinates (s : ℂ) (hs : s ∈ circleParameterDomain)
    (t : unitInterval) :
    ((nativeCircleCycle s hs t : circleFiber s) : ℂ × ℂ) =
      (circleCoordinate ((t : ℝ) : ℂ),
        ((Real.sqrt 3 : ℝ) : ℂ) * circleLiftRoot s ((t : ℝ) : ℂ)) := rfl

lemma circleCoordinate_half : circleCoordinate (1 / 2 : ℂ) = 0 := by
  have hp : circlePhase (1 / 2 : ℂ) = -1 := by
    unfold circlePhase
    rw [show (2 * (Real.pi : ℂ) * I) * (1 / 2 : ℂ) = (Real.pi : ℂ) * I by ring,
      Complex.exp_pi_mul_I]
  norm_num [circleCoordinate, hp]

/-- Nonconstant actual closed cycle; no homological-basis claim is made. -/
theorem nativeCircleCycle_nonconstant (s : ℂ) (hs : s ∈ circleParameterDomain) :
    ∃ t : unitInterval,
      ((nativeCircleCycle s hs t : circleFiber s) : ℂ × ℂ).1 ≠
        ((nativeCircleCycle s hs 0 : circleFiber s) : ℂ × ℂ).1 := by
  refine ⟨⟨1 / 2, by norm_num⟩, ?_⟩
  change circleCoordinate (((1 / 2 : ℝ) : ℂ)) ≠ circleCoordinate 0
  norm_num only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
  rw [circleCoordinate_half, circleCoordinate_zero]
  norm_num

/-- Original differential r du, integrated on the constructed circle lift. -/
def nativeCirclePeriod (s : ℂ) : ℂ :=
  ∫ t : ℝ in (0 : ℝ)..1, circleLiftRoot s (t : ℂ) * circleVelocity (t : ℂ)

lemma nativeCirclePeriod_eq_pullback (s : ℂ) :
    nativeCirclePeriod s = ∫ t : ℝ in (0 : ℝ)..1, circleLiftRoot s (t : ℂ) *
      deriv (fun x : ℝ => circleCoordinate (x : ℂ)) t := by
  unfold nativeCirclePeriod
  apply intervalIntegral.integral_congr
  intro t ht
  dsimp only
  rw [(circleCoordinate_hasDerivAt (t : ℂ)).comp_ofReal.deriv]

/-- Original differential du/r, on the same lift and orientation. -/
def nativeCircleReciprocalPeriod (s : ℂ) : ℂ :=
  ∫ t : ℝ in (0 : ℝ)..1, circleVelocity (t : ℂ) / circleLiftRoot s (t : ℂ)

theorem nativeCirclePeriod_integrable {s : ℂ} (hs : s ∈ circleParameterDomain) :
    IntervalIntegrable (fun t : ℝ => circleLiftRoot s (t : ℂ) * circleVelocity (t : ℂ))
      volume 0 1 :=
  ((circleLiftRoot_real_continuous hs).mul circleVelocity_real_continuous).intervalIntegrable 0 1

theorem nativeCircleReciprocalPeriod_integrable {s : ℂ} (hs : s ∈ circleParameterDomain) :
    IntervalIntegrable (fun t : ℝ => circleVelocity (t : ℂ) / circleLiftRoot s (t : ℂ))
      volume 0 1 :=
  (circleVelocity_real_continuous.div (circleLiftRoot_real_continuous hs)
    (circleLiftRoot_real_ne_zero hs)).intervalIntegrable 0 1

/-- Exact coordinate normalization of the actual Weierstrass differential Y dX. -/
theorem nativeCirclePeriod_weierstrass_scale (s : ℂ) :
    (∫ t : ℝ in (0 : ℝ)..1, (((Real.sqrt 3 : ℝ) : ℂ) * circleLiftRoot s (t : ℂ)) *
      circleVelocity (t : ℂ)) = ((Real.sqrt 3 : ℝ) : ℂ) * nativeCirclePeriod s := by
  unfold nativeCirclePeriod
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t ht
  ring

end WP.Analysis.PainleveNativeCircle
