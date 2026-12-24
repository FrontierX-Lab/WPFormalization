import Papers.WP.Proof.Analysis.Painleve.CCH.NativeCirclePeriod

/-! Genuine joint continuity and parameter jets of the already constructed
circle lift. All derivatives follow from its actual square identity, without
analytic/derivative/period hypotheses added to the parameter domain. -/
noncomputable section
namespace WP.Analysis.PainleveNativeCircle
open Complex Set Filter PainleveNativeElliptic
open scoped Topology

lemma circleLiftRoot_joint_continuous :
    ContinuousOn (fun p : ℂ × ℝ => circleLiftRoot p.1 (p.2 : ℂ))
      (circleParameterDomain ×ˢ Icc (0 : ℝ) 1) := by
  have hc : Continuous (fun p : ℂ × ℝ => circleCoordinate (p.2 : ℂ)) :=
    circleCoordinate_real_continuous.comp continuous_snd
  have hF : Continuous (fun p : ℂ × ℝ => nativeCubic (circleCoordinate (p.2 : ℂ)) p.1) :=
    (((hc.pow 3).div_const 3).add (hc.pow 2)).add continuous_fst
  have hG : Continuous (fun p : ℂ × ℝ =>
      nativeCubic (circleCoordinate (p.2 : ℂ)) circleReference) :=
    (((hc.pow 3).div_const 3).add (hc.pow 2)).add continuous_const
  have hratio : Continuous (fun p : ℂ × ℝ => circleFiberRatio p.1 (p.2 : ℂ)) :=
    hF.div hG (fun p => circle_cubic_parameter_ne_zero circleReference_mem p.2)
  have href : Continuous (fun t : ℝ => circleReferenceRoot (t : ℂ)) :=
    continuous_iff_continuousAt.mpr fun t =>
      (circleReferenceRoot_real_analytic t).differentiableAt.hasDerivAt.comp_ofReal.continuousAt
  have hsqrt : ContinuousOn (fun p : ℂ × ℝ => sqrt (circleFiberRatio p.1 (p.2 : ℂ)))
      (circleParameterDomain ×ˢ Icc (0 : ℝ) 1) :=
    Complex.continuousOn_sqrt.comp hratio.continuousOn
      (fun p hp => circleFiberRatio_real_slit hp.1 p.2)
  exact ((href.comp continuous_snd).continuousOn).mul hsqrt

lemma circleLiftRoot_inverse_power_joint_continuous (n : ℕ) :
    ContinuousOn (fun p : ℂ × ℝ => 1 / circleLiftRoot p.1 (p.2 : ℂ) ^ n)
      (circleParameterDomain ×ˢ Icc (0 : ℝ) 1) :=
  continuousOn_const.div (circleLiftRoot_joint_continuous.pow n)
    (fun p hp => pow_ne_zero n (circleLiftRoot_real_ne_zero hp.1 p.2))

/-- Exact first parameter derivative on the chosen sheet. -/
theorem circleLiftRoot_parameter_hasDerivAt {s : ℂ} (hs : s ∈ circleParameterDomain) (t : ℝ) :
    HasDerivAt (fun q => circleLiftRoot q (t : ℂ)) (1 / (2 * circleLiftRoot s (t : ℂ))) s := by
  have hR := (circleLiftRoot_parameter_analytic hs t).differentiableAt.hasDerivAt
  have hF : HasDerivAt (fun q => nativeCubic (circleCoordinate (t : ℂ)) q) 1 s := by
    convert (((hasDerivAt_const s ((circleCoordinate (t : ℂ)) ^ 3 / 3)).add
      (hasDerivAt_const s ((circleCoordinate (t : ℂ)) ^ 2))).add (hasDerivAt_id s)) using 1
    · rfl
    · norm_num
  have he : 2 * circleLiftRoot s (t : ℂ) * deriv (fun q => circleLiftRoot q (t : ℂ)) s = 1 := by
    simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one] using
      (hR.pow 2).unique (hF.congr_of_eventuallyEq
        (Eventually.of_forall (fun q => circleLiftRoot_square q t)))
  have hd : deriv (fun q => circleLiftRoot q (t : ℂ)) s =
      1 / (2 * circleLiftRoot s (t : ℂ)) := by
    apply (eq_div_iff (mul_ne_zero (by norm_num) (circleLiftRoot_real_ne_zero hs t))).mpr
    linear_combination he
  rwa [hd] at hR

theorem circleLiftRoot_parameter_inverse_hasDerivAt {s : ℂ}
    (hs : s ∈ circleParameterDomain) (t : ℝ) :
    HasDerivAt (fun q => 1 / circleLiftRoot q (t : ℂ))
      (-1 / (2 * circleLiftRoot s (t : ℂ) ^ 3)) s := by
  have hh := (hasDerivAt_const s (1 : ℂ)).div
    (circleLiftRoot_parameter_hasDerivAt hs t) (circleLiftRoot_real_ne_zero hs t)
  convert hh using 1
  field_simp [circleLiftRoot_real_ne_zero hs t]
  ring

theorem circleLiftRoot_parameter_second_hasDerivAt {s : ℂ}
    (hs : s ∈ circleParameterDomain) (t : ℝ) :
    HasDerivAt (deriv (fun q => circleLiftRoot q (t : ℂ)))
      (-1 / (4 * circleLiftRoot s (t : ℂ) ^ 3)) s := by
  have hh := (hasDerivAt_const s (1 : ℂ)).div
    ((circleLiftRoot_parameter_hasDerivAt hs t).const_mul 2)
    (mul_ne_zero (by norm_num) (circleLiftRoot_real_ne_zero hs t))
  have hval : (0 * (2 * circleLiftRoot s (t : ℂ)) -
      1 * (2 * (1 / (2 * circleLiftRoot s (t : ℂ))))) /
        (2 * circleLiftRoot s (t : ℂ)) ^ 2 = -1 / (4 * circleLiftRoot s (t : ℂ) ^ 3) := by
    field_simp [circleLiftRoot_real_ne_zero hs t]
    ring
  rw [hval] at hh
  apply hh.congr_of_eventuallyEq
  filter_upwards [circleParameterDomain_open.mem_nhds hs] with q hq
  exact (circleLiftRoot_parameter_hasDerivAt hq t).deriv

end WP.Analysis.PainleveNativeCircle
