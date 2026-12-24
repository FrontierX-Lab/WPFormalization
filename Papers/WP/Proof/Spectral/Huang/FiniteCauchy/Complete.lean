import Papers.WP.Proof.Spectral.Huang.FiniteCauchy.ParameterIntegral
import Papers.WP.Proof.Spectral.Huang.ModelCauchy.Complete

/-! The actual finite-deformation remainder, retaining BOTH original tails.
All finite pieces and the old infinite tails are holomorphic outside|v|>q. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency.types false
universe u v w
namespace WP.V5.Spectral.FiniteCauchy
open MeasureTheory Set Complex Filter CriticalCountProof ShiftedFourier ActualResolvent ModelCauchy ModelZeta ZetaSplit
open WP.V5.Task2.CriticalMoving.Next
open scoped _root_.Topology

def complexContourKernel (b : HuangBump) (Z : Waist → ℂ → ℂ) (S : ℝ) (v z : ℂ) : ℂ :=
  sourceMultiplierF b z/(v-sourceMultiplierF b z)*splitRemainder Z S z

lemma complex_contour_ofReal (b : HuangBump) (Z : Waist → ℂ → ℂ) (S v : ℝ) (z : ℂ) :
    complexContourKernel b Z S (v : ℂ) z=hContourKernel b Z S v z := rfl

def verticalCurve (sigma r : ℝ) : ℂ := (sigma : ℂ)-Complex.I*(r : ℂ)
def lowerCurve (R x : ℝ) : ℂ := (x : ℂ)+((-R : ℝ) : ℂ)*Complex.I
def upperCurve (R x : ℝ) : ℂ := (x : ℂ)+(R : ℂ)*Complex.I

def contourPiece (b : HuangBump) (Z : Waist → ℂ → ℂ) (S a : ℝ)
    (curve : ℝ → ℂ) (s : Set ℝ) (v : ℂ) : ℂ :=
  cauchyIntegralOn s (fun r => sourceMultiplierF b (curve r))
    (curveNumerator b a (splitRemainder Z S) curve) v

def contourRemainder (b : HuangBump) (Z : Waist → ℂ → ℂ) (S a sigma0 R : ℝ) (v : ℂ) : ℂ :=
  ((1/(2*Real.pi) : ℝ) : ℂ) *
    (contourPiece b Z S a (verticalCurve 2) ((Icc (-R) R)ᶜ) v +
      contourPiece b Z S a (verticalCurve sigma0) (Icc (-R) R) v +
      Complex.I*(contourPiece b Z S a (lowerCurve R) (Icc sigma0 2) v -
        contourPiece b Z S a (upperCurve R) (Icc sigma0 2) v))

lemma actual_contour_remainder_analytic (b : HuangBump) (Z : Waist → ℂ → ℂ)
    (S a sigma0 R q K : ℝ) (ha : a<sigma0) (h0 : sigma0<1) (hR : 0<R)
    (hH : AnalyticOnNhd ℂ (splitRemainder Z S) (rightHalfPlane a))
    (hK : ∀ r : ℝ, ‖splitRemainder Z S (verticalCurve 2 r)‖≤K)
    (hNew : ∀ r : ℝ, ‖sourceMultiplierF b (verticalCurve sigma0 r)‖<q)
    (hHorizontal : ∀ x ∈ Icc sigma0 2, ∀ r : ℝ, |r|=R →
      ‖sourceMultiplierF b (verticalCurve x r)‖<q)
    (hOld : ∀ r : ℝ, R≤|r| → ‖sourceMultiplierF b (verticalCurve 2 r)‖<q) :
    AnalyticOnNhd ℂ (contourRemainder b Z S a sigma0 R) {v : ℂ | q<‖v‖} := by
  have htail : AnalyticOnNhd ℂ
      (contourPiece b Z S a (verticalCurve 2) ((Icc (-R) R)ᶜ)) {v : ℂ | q<‖v‖} := by
    apply actual_original_tail_piece_analytic b a 2 R q (splitRemainder Z S) hH (by linarith) K hK
    intro r hr
    apply hOld r
    have hh : ¬ |r|≤R := by intro hh; exact hr (abs_le.mp hh)
    exact (lt_of_not_ge hh).le
  have hcenter : AnalyticOnNhd ℂ
      (contourPiece b Z S a (verticalCurve sigma0) (Icc (-R) R)) {v : ℂ | q<‖v‖} := by
    apply actual_finite_piece_analytic b a (splitRemainder Z S) hH (verticalCurve sigma0)
      (by unfold verticalCurve; fun_prop) (-R) R q
    · intro r _hr
      simpa only [verticalCurve, Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        zero_mul, Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero] using ha
    · intro r _hr
      exact hNew r
  have hlower : AnalyticOnNhd ℂ
      (contourPiece b Z S a (lowerCurve R) (Icc sigma0 2)) {v : ℂ | q<‖v‖} := by
    apply actual_finite_piece_analytic b a (splitRemainder Z S) hH (lowerCurve R)
      (by unfold lowerCurve; fun_prop) sigma0 2 q
    · intro x hx
      have hh : (lowerCurve R x).re=x := by simp [lowerCurve]
      rw [hh]
      exact ha.trans_le hx.1
    · intro x hx
      have he : lowerCurve R x=verticalCurve x R := by unfold lowerCurve verticalCurve; push_cast; ring
      rw [he]
      exact hHorizontal x hx R (abs_of_pos hR)
  have hupper : AnalyticOnNhd ℂ
      (contourPiece b Z S a (upperCurve R) (Icc sigma0 2)) {v : ℂ | q<‖v‖} := by
    apply actual_finite_piece_analytic b a (splitRemainder Z S) hH (upperCurve R)
      (by unfold upperCurve; fun_prop) sigma0 2 q
    · intro x hx
      have hh : (upperCurve R x).re=x := by simp [upperCurve]
      rw [hh]
      exact ha.trans_le hx.1
    · intro x hx
      have he : upperCurve R x=verticalCurve x (-R) := by unfold upperCurve verticalCurve; push_cast; ring
      rw [he]
      exact hHorizontal x hx (-R) (by rw [abs_neg, abs_of_pos hR])
  unfold contourRemainder
  exact analyticOnNhd_const.mul ((htail.add hcenter).add (analyticOnNhd_const.mul (hlower.sub hupper)))

lemma contour_piece_eq_setIntegral (b : HuangBump) (Z : Waist → ℂ → ℂ)
    (S a : ℝ) (curve : ℝ → ℂ) (s : Set ℝ) (hs : MeasurableSet s)
    (hmaps : ∀ r ∈ s, a<(curve r).re) (v : ℂ) :
    contourPiece b Z S a curve s v = ∫ r : ℝ in s, complexContourKernel b Z S v (curve r) := by
  unfold contourPiece cauchyIntegralOn
  rw [integral_indicator hs]
  apply setIntegral_congr_fun hs
  intro r hr
  dsimp only [curveNumerator, complexContourKernel]
  rw [right_extension_eq a (splitRemainder Z S) (curve r) (hmaps r hr)]
  ring


lemma contour_piece_eq_interval (b : HuangBump) (Z : Waist → ℂ → ℂ)
    (S a : ℝ) (curve : ℝ → ℂ) (l u : ℝ) (hlu : l≤u)
    (hmaps : ∀ r ∈ Icc l u, a<(curve r).re) (v : ℂ) :
    contourPiece b Z S a curve (Icc l u) v =
      ∫ r : ℝ in l..u, complexContourKernel b Z S v (curve r) := by
  rw [contour_piece_eq_setIntegral b Z S a curve (Icc l u) measurableSet_Icc hmaps,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hlu]

lemma vertical_minus_integral_eq_plus (Q : ℂ → ℂ) (sigma R : ℝ) :
    (∫ r : ℝ in (-R)..R, Q (verticalCurve sigma r)) =
      ∫ r : ℝ in (-R)..R, Q ((sigma : ℂ)+(r : ℂ)*Complex.I) := by
  calc
    _ = ∫ r : ℝ in (-R)..R, (fun y : ℝ => Q ((sigma : ℂ)+(y : ℂ)*Complex.I)) (-r) := by
      apply intervalIntegral.integral_congr
      intro r _hr
      change Q (verticalCurve sigma r)=Q ((sigma : ℂ)+((-r : ℝ) : ℂ)*Complex.I)
      apply congrArg Q
      unfold verticalCurve
      push_cast
      ring
    _ = _ := by
      simpa only [neg_neg] using intervalIntegral.integral_comp_neg
        (f := fun y : ℝ => Q ((sigma : ℂ)+(y : ℂ)*Complex.I)) (a := -R) (b := R)

lemma rectangle_vertical_identity (L U V W : ℂ)
    (h : L-U+Complex.I*V-Complex.I*W=0) : V=W+Complex.I*(L-U) := by
  have hII : Complex.I*Complex.I=(-1 : ℂ) := by simpa only [pow_two] using Complex.I_sq
  have hi : Complex.I*V=Complex.I*W-(L-U) := by linear_combination h
  calc
    V = -Complex.I*(Complex.I*V) := by rw [← mul_assoc, neg_mul, hII]; ring
    _ = -Complex.I*(Complex.I*W-(L-U)) := by rw [hi]
    _ = _ := by rw [mul_sub, ← mul_assoc, neg_mul, hII]; ring

lemma actual_h_contour_remainder_equality (b : HuangBump) (Z : Waist → ℂ → ℂ)
    (S a sigma0 R K v : ℝ) (ha : a<sigma0) (h0 : 1/2 ≤ sigma0) (h01 : sigma0<1) (hR : 0<R)
    (hH : AnalyticOnNhd ℂ (splitRemainder Z S) (rightHalfPlane a))
    (hK0 : 0≤K) (hK : ∀ r : ℝ, ‖splitRemainder Z S (verticalCurve 2 r)‖≤K)
    (hv : (sourceMultiplierF b (2 : ℂ)).re<v) :
    ((1/(2*Real.pi) : ℝ) : ℂ)*(∫ r : ℝ, hContourKernel b Z S v (verticalCurve 2 r)) =
      contourRemainder b Z S a sigma0 R (v : ℂ) := by
  let Q : ℂ → ℂ := hContourKernel b Z S v
  have h2 : a<2 := by linarith
  have hre (t r : ℝ) : (verticalCurve t r).re=t := by simp [verticalCurve]
  have hHi : Continuous (fun r : ℝ => splitRemainder Z S (verticalCurve 2 r)) :=
    hH.continuousOn.comp_continuous (by unfold verticalCurve; fun_prop)
      (fun r => by change a<(verticalCurve 2 r).re; rwa [hre])
  obtain ⟨hM,_hreal,hFi,hFb⟩ := actual_source_multiplier_vertical_bound b 2
  have hQi : Integrable (fun r : ℝ => Q (verticalCurve 2 r)) := by
    have hh := (geometric_integral_hasSum
      (fun r : ℝ => sourceMultiplierF b (verticalCurve 2 r))
      (fun r : ℝ => splitRemainder Z S (verticalCurve 2 r))
      ((sourceMultiplierF b (2 : ℂ)).re) K v hM hK0 hv hFi hHi.aestronglyMeasurable hFb hK).1
    exact hh
  have hMaps (t : ℝ) (ht : a<t) (s : Set ℝ) : ∀ r ∈ s, a<(verticalCurve t r).re := by
    intro r _hr
    rwa [hre]
  have hCenter := contour_piece_eq_interval b Z S a (verticalCurve 2) (-R) R (by linarith)
    (hMaps 2 h2 _) (v : ℂ)
  have hNew := contour_piece_eq_interval b Z S a (verticalCurve sigma0) (-R) R (by linarith)
    (hMaps sigma0 ha _) (v : ℂ)
  simp only [complex_contour_ofReal] at hCenter hNew
  rw [vertical_minus_integral_eq_plus] at hCenter hNew
  have hMapLower : ∀ x ∈ Icc sigma0 2, a<(lowerCurve R x).re := by
    intro x hx
    have hh : (lowerCurve R x).re=x := by simp [lowerCurve]
    rw [hh]
    exact ha.trans_le hx.1
  have hMapUpper : ∀ x ∈ Icc sigma0 2, a<(upperCurve R x).re := by
    intro x hx
    have hh : (upperCurve R x).re=x := by simp [upperCurve]
    rw [hh]
    exact ha.trans_le hx.1
  have hLower := contour_piece_eq_interval b Z S a (lowerCurve R) sigma0 2 (by linarith) hMapLower (v : ℂ)
  have hUpper := contour_piece_eq_interval b Z S a (upperCurve R) sigma0 2 (by linarith) hMapUpper (v : ℂ)
  simp only [complex_contour_ofReal] at hLower hUpper
  have hTail := contour_piece_eq_setIntegral b Z S a (verticalCurve 2) ((Icc (-R) R)ᶜ)
    measurableSet_Icc.compl (hMaps 2 h2 _) (v : ℂ)
  simp only [complex_contour_ofReal] at hTail
  have hCenterSet := contour_piece_eq_setIntegral b Z S a (verticalCurve 2) (Icc (-R) R)
    measurableSet_Icc (hMaps 2 h2 _) (v : ℂ)
  simp only [complex_contour_ofReal] at hCenterSet
  have hp := integral_add_compl (s := Icc (-R) R) measurableSet_Icc hQi
  rw [← hTail, ← hCenterSet] at hp
  have hr := actual_finite_h_deformation b Z S a sigma0 2 v R ha h0 (by linarith) hR.le hv hH
  have hVert := rectangle_vertical_identity _ _ _ _ hr
  unfold contourRemainder
  rw [hNew, hLower, hUpper]
  rw [← hCenter] at hVert
  change ((1/(2*Real.pi) : ℝ) : ℂ)*(∫ r : ℝ, Q (verticalCurve 2 r)) = _
  rw [← hp, hVert]
  dsimp only [lowerCurve, upperCurve]
  ring


open WP WP.External CriticalMeanSource IntegratedAnalytic
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Spectral.NativeFullAssembly
open WP.External.PlanarJordanGeometry WP.External.PlanarRegionGeometry

/-- The actual NORMAL source supplies ALL inputs internally: its split,
its original-line H bound, and its actual finite deformation contour. -/
theorem exists_actual_holomorphic_contour_remainder {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
    (A : HuangCarrierGeometry G H)
    (B : SourceBundle A.ambient A.complete_domain) (W : ClassicalWPSource B)
    (D : ClassicalBorderedWPSource W A.bordered)
    (F : SchulzeExact.NormalSourceFamily)
    (BG : ∀ s : Waist, CoreGeodesicBackground s)
    (J : PlanarJordanClassics) (PC : PlanarRegionClassics)
    (Z : Waist → ℂ → ℂ) (hZ : ActualZetaContinuation Z)
    (b : HuangBump) (q : ℝ) (hq : 1<q) :
    ∃ a sigma0 S R : ℝ, 1/2<a ∧ a<sigma0 ∧ sigma0<1 ∧ 0<S ∧ 0<R ∧
      AnalyticOnNhd ℂ (splitRemainder Z S) (rightHalfPlane a) ∧
      (∀ z : ℂ, 1<z.re → actualA Z z=modelIntegral S z+splitRemainder Z S z) ∧
      AnalyticOnNhd ℂ (contourRemainder b Z S a sigma0 R) {v : ℂ | q<‖v‖} ∧
      ∀ v : ℝ, (sourceMultiplierF b (2 : ℂ)).re<v →
        ((1/(2*Real.pi) : ℝ) : ℂ)*(∫ r : ℝ, hContourKernel b Z S v (verticalCurve 2 r)) =
          contourRemainder b Z S a sigma0 R (v : ℂ) := by
  obtain ⟨sigma0,R,h0,h01,hR,hNew,hHorizontal,hOld⟩ :=
    source_deformation_contour_small b q 2 hq (by norm_num)
  obtain ⟨a,S,ha,ha0,_ha1,hS,hH,hSplit⟩ :=
    source_actual_zeta_integral_split G H A B W D F Z hZ sigma0 h0
  obtain ⟨mu,hmu,_huniq⟩ := PositiveOrbital.exists_unique_actual_orbital_measure G H A B W D BG J PC
  let : IsLocallyFiniteMeasure mu := hmu.2.1
  have heq (z : ℂ) (hz : 1<z.re) := (hSplit z hz).2
  obtain ⟨K,hK0,hK⟩ := actual_original_h_vertical_bound mu hmu.2.2 Z hZ S 2 (by norm_num) heq
  refine ⟨a,sigma0,S,R,ha,ha0,h01,hS,hR,hH,heq,?_,?_⟩
  · exact actual_contour_remainder_analytic b Z S a sigma0 R q K ha0 h01 hR hH hK hNew hHorizontal hOld
  · intro v hv
    exact actual_h_contour_remainder_equality b Z S a sigma0 R K v ha0 h0.le h01 hR hH hK0.le hK hv


/-- The original actual Cauchy difference equals a TRUE holomorphic
remainder near infinity. All distributions, split/contour parameters and
estimates are internally constructed from the same normal source. -/
theorem exists_actual_cauchy_model_difference {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
    (A : HuangCarrierGeometry G H)
    (B : SourceBundle A.ambient A.complete_domain) (W : ClassicalWPSource B)
    (D : ClassicalBorderedWPSource W A.bordered)
    (F : SchulzeExact.NormalSourceFamily)
    (BG : ∀ s : Waist, CoreGeodesicBackground s)
    (J : PlanarJordanClassics) (PC : PlanarRegionClassics)
    (Z : Waist → ℂ → ℂ) (hZ : ActualZetaContinuation Z)
    (b : HuangBump) (E : ActualWeightedExtension G H A b) (q : ℝ) (hq : 1<q) :
    ∃ (T : WP.V5.Task2.CriticalMoving.ComplexDistribution) (C : ℂ → ℂ) (a sigma0 S R : ℝ),
      (∀ phi : WP.V5.Task2.CriticalMoving.RealTest, T phi =
        ((E.functional 3 phi-2*E.functional 2 phi+E.functional 1 phi : ℝ) : ℂ)) ∧
      Distribution.dsupport (fun phi : WP.V5.Task2.CriticalMoving.RealTest => T phi) ⊆ Icc 0 (huangMultiplierA b) ∧
      WP.V5.Task2.CriticalMoving.CauchyRepresentation T C ∧
      DifferentiableOn ℂ C
        (Complex.ofReal '' Distribution.dsupport (fun phi : WP.V5.Task2.CriticalMoving.RealTest => T phi))ᶜ ∧
      1/2<a ∧ a<sigma0 ∧ sigma0<1 ∧ 0<S ∧ 0<R ∧
      AnalyticOnNhd ℂ (contourRemainder b Z S a sigma0 R) {v : ℂ | q<‖v‖} ∧
      ∀ v : ℝ, (sourceMultiplierF b (2 : ℂ)).re<v →
        C (v : ℂ) - (∫ s : ℝ in Ioc 0 S, (FunnelLaplace.waistWeight s : ℂ) *
          (sourceMultiplierF b (modelExponent s : ℂ)/
            ((v : ℂ)-sourceMultiplierF b (modelExponent s : ℂ)))) =
          contourRemainder b Z S a sigma0 R (v : ℂ) := by
  obtain ⟨a,sigma0,S,R,ha,ha0,h01,hS,hR,_hH,hSplit,hD,hEval⟩ :=
    exists_actual_holomorphic_contour_remainder G H A B W D F BG J PC Z hZ b q hq
  obtain ⟨T,C,hT,hs,hC,han,hCv⟩ :=
    source_actual_cauchy_contour G H A B W D BG J PC b E
  refine ⟨T,C,a,sigma0,S,R,hT,hs,hC,han,ha,ha0,h01,hS,hR,hD,?_⟩
  intro v hv
  obtain ⟨hAi,hAeq⟩ := hCv Z hZ 2 v (by norm_num) hv
  obtain ⟨hMi,_hRHS,hMeq⟩ := source_actual_model_cauchy b 2 v S (by norm_num) hS hv
  have hPoint (r : ℝ) : hContourKernel b Z S v (verticalCurve 2 r) =
      sourceMultiplierF b (verticalCurve 2 r)/((v : ℂ)-sourceMultiplierF b (verticalCurve 2 r))*
        actualA Z (verticalCurve 2 r) -
      sourceMultiplierF b (verticalCurve 2 r)/((v : ℂ)-sourceMultiplierF b (verticalCurve 2 r))*
        modelIntegral S (verticalCurve 2 r) := by
    have hz : 1<(verticalCurve 2 r).re := by simp [verticalCurve]
    rw [hSplit _ hz]
    unfold hContourKernel
    ring
  have hIntegral :
      ((1/(2*Real.pi) : ℝ) : ℂ)*(∫ r : ℝ, hContourKernel b Z S v (verticalCurve 2 r)) =
      ((1/(2*Real.pi) : ℝ) : ℂ)*(∫ r : ℝ,
        sourceMultiplierF b (verticalCurve 2 r)/((v : ℂ)-sourceMultiplierF b (verticalCurve 2 r))*
          actualA Z (verticalCurve 2 r)) -
      ((1/(2*Real.pi) : ℝ) : ℂ)*(∫ r : ℝ,
        sourceMultiplierF b (verticalCurve 2 r)/((v : ℂ)-sourceMultiplierF b (verticalCurve 2 r))*
          modelIntegral S (verticalCurve 2 r)) := by
    simp_rw [hPoint]
    dsimp only [verticalCurve]
    rw [integral_sub hAi hMi, mul_sub]
  rw [hAeq, ← hMeq]
  exact hIntegral.symm.trans (hEval v hv)

end WP.V5.Spectral.FiniteCauchy
