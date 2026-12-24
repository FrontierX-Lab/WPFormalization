import Papers.WP.Proof.HigherOrder.V5GaussianFiniteAmplitudes

set_option maxHeartbeats 4800000
noncomputable section
namespace WP.HigherOrder.V5
open Set Filter MeasureTheory WP.Analysis
open WP.V5.Task2.HigherOrder.Remaining3
open scoped Topology

lemma gaussian_segment_reverse_on_ball (F : ℂ → ℂ) (R : ℝ)
    (hF : AnalyticOnNhd ℂ F (Metric.ball 0 R)) (a b : ℂ)
    (ha : a ∈ Metric.ball (0:ℂ) R) (hb : b ∈ Metric.ball (0:ℂ) R) :
    complexSegmentIntegral F a b= -complexSegmentIntegral F b a := by
  obtain ⟨A,hA⟩ := hF.differentiableOn.isExactOn_ball
  have hseg (c d : ℂ) (hc : c ∈ Metric.ball (0:ℂ) R) (hd : d ∈ Metric.ball (0:ℂ) R) :
      complexSegmentIntegral F c d=A d-A c := by
    have hpoint (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : c+(t:ℂ)*(d-c) ∈ Metric.ball (0:ℂ) R := by
      simpa only [Complex.real_smul] using (convex_ball (0:ℂ) R).add_smul_sub_mem hc hd ht
    apply complexSegmentIntegral_primitive A F c d
    · intro t ht
      exact hA _ (hpoint t ht)
    · have hm : Continuous (fun t : ℝ => c+(t:ℂ)*(d-c)) := by fun_prop
      exact hF.continuousOn.comp hm.continuousOn hpoint
  rw [hseg a b ha hb,hseg b a hb ha]
  ring

def gaussianFiniteSourceIntegrand {p : ℕ} {Ω U : Set ℂ} {S Bc Yc : ℂ → ℂ} {ν : ℝ}
    (L : ℕ → ℂ → ℂ) (D : GaussianOrdinaryData p Ω U S Bc Yc ν)
    (h : ℝ) (J : ℕ) (Y u : ℂ) : ℂ :=
  Complex.exp ((h:ℂ)*D.phase (Y,u))*gaussianFinitePremorseAmplitude L D h J Y u

def gaussianFiniteIntegrand {p : ℕ} {Ω U : Set ℂ} {S Bc Yc : ℂ → ℂ} {ν : ℝ}
    (L : ℕ → ℂ → ℂ) (D : GaussianOrdinaryData p Ω U S Bc Yc ν)
    (h : ℝ) (J : ℕ) (Y w : ℂ) : ℂ :=
  Complex.exp (-(h:ℂ)*w^2/2)*finiteGaussianAmplitude L D h J Y w

lemma gaussian_finite_source_integrand_analytic (p : ℕ) (Ω U : Set ℂ) (S Bc Yc : ℂ → ℂ)
    (ν : ℝ) (D : GaussianOrdinaryData p Ω U S Bc Yc ν) (L : ℕ → ℂ → ℂ)
    (hL : ∀ s, AnalyticOnNhd ℂ (L s) Ω) (h : ℝ) (J : ℕ) (Y : ℂ) (hY : Y ∈ D.domain) :
    AnalyticOnNhd ℂ (gaussianFiniteSourceIntegrand L D h J Y) (Metric.ball 0 (4*D.radius)) := by
  intro u hu
  exact ((analyticAt_const.mul (D.phase_analytic (Y,u) ⟨hY,hu⟩).curry_right).cexp).mul
    (gaussian_finite_premorse_analytic p Ω U S Bc Yc ν D L hL h J Y hY u hu)

lemma gaussian_finite_integrand_analytic (p : ℕ) (Ω U : Set ℂ) (S Bc Yc : ℂ → ℂ)
    (ν : ℝ) (D : GaussianOrdinaryData p Ω U S Bc Yc ν) (L : ℕ → ℂ → ℂ)
    (hT : ∀ s, AnalyticOnNhd ℂ (gaussianTransformedAmplitude L D s)
      (D.domain ×ˢ Metric.ball 0 (2*D.radius))) (h : ℝ) (J : ℕ) (Y : ℂ) (hY : Y ∈ D.domain) :
    AnalyticOnNhd ℂ (gaussianFiniteIntegrand L D h J Y) (Metric.ball 0 (2*D.radius)) := by
  intro u hu
  exact (((analyticAt_const.mul (analyticAt_id.pow 2)).div_const).cexp).mul
    (gaussian_finite_transformed_analytic p Ω U S Bc Yc ν D L hT h J Y hY u hu)

/-- The exact source contour identity, with the original finite J and both
oriented endpoint connectors, holds for the SAME actual Morse inverse. -/
lemma gaussian_exact_contour_deformation (p : ℕ) (Ω U : Set ℂ) (S Bc Yc : ℂ → ℂ)
    (ν : ℝ) (D : GaussianOrdinaryData p Ω U S Bc Yc ν) (L : ℕ → ℂ → ℂ)
    (hL : ∀ s, AnalyticOnNhd ℂ (L s) Ω)
    (hT : ∀ s, AnalyticOnNhd ℂ (gaussianTransformedAmplitude L D s)
      (D.domain ×ˢ Metric.ball 0 (2*D.radius)))
    (τ Cn : ℝ) (hcut : GaussianCutoffControl D τ Cn)
    (Y : ℂ) (hY : Y ∈ D.domain) (h : ℝ) (J : ℕ) :
    premorseIntegral L D h τ J Y-gaussianIntegral L D h τ J Y=
      -(Real.sqrt h/(2*Real.pi):ℂ)*
        (segmentIntegral (gaussianFiniteIntegrand L D h J Y) (-(τ:ℂ))
          (gaussianNormalizingW D.phase (Y,-(τ:ℂ)))+
        segmentIntegral (gaussianFiniteIntegrand L D h J Y)
          (gaussianNormalizingW D.phase (Y,(τ:ℂ))) (τ:ℂ)) := by
  let r : ℝ := D.radius
  let f : ℂ → ℂ := gaussianFiniteSourceIntegrand L D h J Y
  let Uinv : ℂ → ℂ := fun w => D.morseInverse (Y,w)
  let G : ℂ → ℂ := gaussianFiniteIntegrand L D h J Y
  let g : ℂ → ℂ := fun w => f (Uinv w)*deriv Uinv w
  let am : ℂ := gaussianNormalizingW D.phase (Y,-(τ:ℂ))
  let ap : ℂ := gaussianNormalizingW D.phase (Y,(τ:ℂ))
  have hr : 0 < r := D.radius_pos
  have hτ : 0 < τ := hcut.1
  have hτr : τ < r := hcut.2.1
  have hτ2 : τ < 2*r := by linarith only [hτr,hr]
  have hτ4 : τ < 4*r := by linarith only [hτr,hr]
  have hf := gaussian_finite_source_integrand_analytic p Ω U S Bc Yc ν D L hL h J Y hY
  have hG := gaussian_finite_integrand_analytic p Ω U S Bc Yc ν D L hT h J Y hY
  have hUdiff : DifferentiableOn ℂ Uinv (Metric.ball 0 (2*r)) := by
    intro w hw
    have hwn : ‖w‖ < 2*r := by simpa only [Metric.mem_ball,dist_zero_right] using hw
    have hw4 : w ∈ Metric.ball (0:ℂ) (4*D.radius) := by
      simpa only [Metric.mem_ball,dist_zero_right] using hwn.trans (by linarith only [hr])
    exact (D.inverse_analytic (Y,w) ⟨hY,hw4⟩).curry_right.differentiableAt.differentiableWithinAt
  have hUmap : MapsTo Uinv (Metric.ball 0 (2*r)) (Metric.ball 0 (4*r)) := by
    intro w hw
    have hwn : ‖w‖ < 2*r := by simpa only [Metric.mem_ball,dist_zero_right] using hw
    simpa only [Metric.mem_ball,dist_zero_right] using (D.inverse_equations Y hY w hwn).1
  have hEq (w : ℂ) (hw : w ∈ Metric.ball (0:ℂ) (2*r)) : g w=G w := by
    have hwn : ‖w‖ < 2*r := by simpa only [Metric.mem_ball,dist_zero_right] using hw
    have hi := D.inverse_equations Y hY w hwn
    dsimp only [g,f,Uinv,G,gaussianFiniteSourceIntegrand,gaussianFiniteIntegrand]
    rw [hi.2.2.2.2,mul_assoc,gaussian_finite_amplitude_transform p Ω U S Bc Yc ν D L h J Y w]
    congr 1
    congr 1
    ring
  have hpos : (τ:ℂ) ∈ Metric.ball (0:ℂ) (2*r) := by
    simpa only [Metric.mem_ball,dist_zero_right,Complex.norm_of_nonneg hτ.le] using hτ2
  have hneg : -(τ:ℂ) ∈ Metric.ball (0:ℂ) (2*r) := by simpa only [Metric.mem_ball,dist_zero_right,norm_neg] using hpos
  have hnormm : ‖am‖ < 2*r := (hcut.2.2 Y hY).1 (-(τ:ℂ)) (by rw [norm_neg,Complex.norm_of_nonneg hτ.le])
  have hnormp : ‖ap‖ < 2*r := (hcut.2.2 Y hY).1 (τ:ℂ) (by rw [Complex.norm_of_nonneg hτ.le])
  have hUam : Uinv am= -(τ:ℂ) :=
    (D.inverse_equations Y hY (-(τ:ℂ)) (by simpa only [norm_neg,Complex.norm_of_nonneg hτ.le] using hτ2)).2.2.2.1
  have hUap : Uinv ap=(τ:ℂ) :=
    (D.inverse_equations Y hY (τ:ℂ) (by simpa only [Complex.norm_of_nonneg hτ.le] using hτ2)).2.2.2.1
  have he := finite_analytic_substitution_contour f Uinv τ (2*r) (4*r) am ap hτ hτ2 hτ4
    hf.differentiableOn hUdiff hUmap hnormm hnormp hUam hUap
  have hInt : (∫ w : ℝ in -τ..τ,g (w:ℂ))=∫ w : ℝ in -τ..τ,G (w:ℂ) := by
    apply intervalIntegral.integral_congr
    intro w hw
    have hwI : w ∈ Icc (-τ) τ := by
      simpa only [uIcc_of_le ((neg_nonpos.mpr hτ.le).trans hτ.le)] using hw
    apply hEq
    have hn : |w| ≤ τ := abs_le.mpr ⟨by linarith only [hwI.1],hwI.2⟩
    simpa only [Metric.mem_ball,dist_zero_right,Complex.norm_real,Real.norm_eq_abs] using hn.trans_lt hτ2
  have hSeg (c d : ℂ) (hc : c ∈ Metric.ball (0:ℂ) (2*r)) (hd : d ∈ Metric.ball (0:ℂ) (2*r)) :
      complexSegmentIntegral g c d=complexSegmentIntegral G c d := by
    unfold complexSegmentIntegral
    apply intervalIntegral.integral_congr
    intro t ht
    have htI : t ∈ Icc (0:ℝ) 1 := by simpa only [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] using ht
    dsimp only
    apply congrArg (fun z : ℂ => z*(d-c))
    apply hEq
    simpa only [Complex.real_smul] using (convex_ball (0:ℂ) (2*r)).add_smul_sub_mem hc hd htI
  change (∫ u : ℝ in -τ..τ,f (u:ℂ))-(∫ w : ℝ in -τ..τ,g (w:ℂ))=
    complexSegmentIntegral g (τ:ℂ) ap-complexSegmentIntegral g (-(τ:ℂ)) am at he
  rw [hInt,hSeg _ _ hpos (by simpa only [Metric.mem_ball,dist_zero_right] using hnormp),
    hSeg _ _ hneg (by simpa only [Metric.mem_ball,dist_zero_right] using hnormm)] at he
  rw [gaussian_segment_reverse_on_ball G (2*r) hG (τ:ℂ) ap hpos
    (by simpa only [Metric.mem_ball,dist_zero_right] using hnormp)] at he
  change (Real.sqrt h/(2*Real.pi):ℂ)*(∫ u : ℝ in -τ..τ,f (u:ℂ))-
    (Real.sqrt h/(2*Real.pi):ℂ)*(∫ w : ℝ in -τ..τ,G (w:ℂ))=
    -(Real.sqrt h/(2*Real.pi):ℂ)*(complexSegmentIntegral G (-(τ:ℂ)) am+complexSegmentIntegral G ap (τ:ℂ))
  rw [←mul_sub,he]
  ring

end WP.HigherOrder.V5
