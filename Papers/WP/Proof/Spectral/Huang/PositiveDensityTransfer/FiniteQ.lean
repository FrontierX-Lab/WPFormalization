import Papers.WP.Proof.Spectral.Huang.PositiveDensityTrace.Source
import Papers.WP.Proof.Spectral.Huang.Mean.ExpectedTraceBridges
import Papers.WP.Proof.Spectral.Huang.Mean.MultiplierWindow.Window

/-! The original actual fixed-Q L1 spectral/orbital error, BEFORE taking
any genus or degree limit. No desired spectral limit is an input field. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency.types false
universe u v w
namespace WP.V5.Spectral.PositiveDensityTransfer
open WP.External WP.V5.Local.WPSource CriticalCountProof CriticalMeanProof DetectorProof
open PositiveDensityTrace SharpFirstMoment MeasureTheory Polynomial Real Set Filter
open scoped _root_.Topology

lemma constant_retained_mass_mem (g n : ℕ) (hg : 3 ≤ g) (Y : ℝ) (hY : 1 ≤ Y) :
    1-(n : ℝ)/(surfaceArea g n*Y) ∈ Icc (0 : ℝ) 1 := by
  have hA := surfaceArea_pos g n hg
  have hY0 : 0 < Y := by linarith
  have hr := (removed_area_source_bound g n hg Y hY).1
  have hle : (n : ℝ) ≤ surfaceArea g n*Y := (div_le_iff₀ hY0).mp (by linarith : (n : ℝ)/Y ≤ surfaceArea g n)
  have hfrac := (div_le_one (mul_pos hA hY0)).mpr hle
  have hfrac0 : 0 ≤ (n : ℝ)/(surfaceArea g n*Y) := by positivity
  constructor <;>linarith

lemma constant_polynomial_value_bound (b : HuangBump) (xi : ℝ → ℝ) (F delta : ℝ)
    (hF : ∀ x : ℝ, |x*xi x| ≤ F) (p : Polynomial ℝ)
    (happrox : ∀ x ∈ Icc 0 (huangMultiplierA b), |p.eval x-xi x| ≤ delta) :
    |(Polynomial.X*p).eval (huangMultiplierA b)| ≤ F+huangMultiplierA b*delta := by
  let a := huangMultiplierA b
  have ha : 0 ≤ a := by dsimp [a];linarith [bump_multiplier_gt_one b]
  have hh := happrox a ⟨ha,le_rfl⟩
  have he : (Polynomial.X*p).eval a=a*(p.eval a-xi a)+a*xi a := by simp only [eval_mul,eval_X];ring
  rw [he]
  calc
    _ ≤ |a*(p.eval a-xi a)|+|a*xi a| := abs_add_le _ _
    _ ≤ a*delta+F := add_le_add (by rw [abs_mul,abs_of_nonneg ha];exact mul_le_mul_of_nonneg_left hh ha) (hF a)
    _ = _ := by ring

lemma spectral_orbital_triangle (s h r o id par c : ℝ)
    (heq : r=id+par+o-c) :
    |s-o| ≤ |s-h|+|h-r|+|id|+|par|+|c| := by
  have he : s-o=(s-h)+(h-r)+id+par-c := by rw [heq];ring
  rw [he]
  linarith [abs_add_le (s-h) (h-r),abs_add_le ((s-h)+(h-r)) id,
    abs_add_le ((s-h)+(h-r)+id) par,abs_sub ((s-h)+(h-r)+id+par) c]

variable {P : PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
  (H : HyperbolicCurveGeometry.{u,v,w} G) (A : HuangCarrierGeometry G H)
  (B : WP.V5.Local.Joint.SourceBundle A.ambient A.complete_domain) (W : ClassicalWPSource B)
  (S : SpectralGeometry H) (RH : HuangSpectralRealization G H A S)
include G H A B W S RH

lemma actual_pointwise_spectral_orbital_budget (b : HuangBump) (d : HuangPolynomialData G H A b)
    (xi : ℝ → ℝ) (hxi : ExceptionalTest xi) (eps F I J U : ℝ)
    (heps : 0 < eps) (heps4 : eps < 1/4) (hF : 0 ≤ F) (_hI : 0 ≤ I) (_hJ : 0 ≤ J) (hU : 0 ≤ U)
    (hbound : ∀ x : ℝ, |x*xi x| ≤ F)
    (hwindow : ∀ ell : ℝ, 0 < ell → ell < 1/4 → 1/4-eps < ell →
      exceptionalMultiplier b ell*xi (exceptionalMultiplier b ell)=0)
    (g n Q : ℕ) (hg : 3 ≤ g) (hn : 1 ≤ n) (hQ : 1 ≤ Q)
    (hnU : (n : ℝ) ≤ U*(g : ℝ)) (p : Polynomial ℝ) (delta : ℝ) (hdelta : 0 ≤ delta)
    (hdeg : (Polynomial.X*p).natDegree ≤ Q)
    (happrox : ∀ x ∈ Icc 0 (huangMultiplierA b), |p.eval x-xi x| ≤ delta)
    (hid : |identityTerm b p| ≤ I*delta)
    (hpar : |parabolicTerm b p d.length Q| ≤ J*(Q : ℝ)^2*delta)
    (X : G.Moduli g n (fun _ => 0)) :
    |exceptionalStatistic S b X (fun x => x*xi x)-
      huangPrimitiveOrbital H X (huangPolynomialTest b (Polynomial.X*p)) ((Q : ℝ)*d.length)| ≤
      F*exp (-(2*sqrt eps*d.length)*(Q : ℝ))*(huangPositiveCount S X (1/4-eps) : ℝ)+
      delta*actualTrace A B W g n (by unfold WP.Stable;omega) X b Q 1 d.length+
      (((4*Real.pi+2*Real.pi*U)*I+U*J*(Q : ℝ)^2)*(g : ℝ))*delta+F+huangMultiplierA b*delta := by
  have hlo := actual_retained_trace_loss A B W S RH g n Q hg hn hQ X b d.length eps F
    d.length_ge_one heps heps4 hF (fun x => x*xi x) hbound hwindow
  have hcmp := (smooth_compression_domination G H A B W S RH b d xi hxi g n Q hg hn hQ X).2 p delta hdelta happrox
  have heq := exact_removed_trace G H A B W b d g n Q hg hn hQ p hdeg X
  have hY := truncationHeight_ge_one d.length Q (by linarith [d.length_ge_one])
  have har := removed_area_source_bound g n hg (truncationHeight d.length Q) hY
  have hau : surfaceArea g n-(n : ℝ)/truncationHeight d.length Q ≤
      (4*Real.pi+2*Real.pi*U)*(g : ℝ) :=
    har.2.trans (by nlinarith [mul_le_mul_of_nonneg_left hnU (show (0 : ℝ) ≤ 2*Real.pi by positivity)])
  have hi : |(surfaceArea g n-(n : ℝ)/truncationHeight d.length Q)*identityTerm b p| ≤
      (4*Real.pi+2*Real.pi*U)*(g : ℝ)*(I*delta) := by
    rw [abs_mul,abs_of_nonneg har.1]
    exact mul_le_mul hau hid (abs_nonneg _) (by positivity)
  have hp : |(n : ℝ)*parabolicTerm b p d.length Q| ≤ U*(g : ℝ)*(J*(Q : ℝ)^2*delta) := by
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul hnU hpar (abs_nonneg _) (by positivity)
  have hc := constant_retained_mass_mem g n hg (truncationHeight d.length Q) hY
  have hv := constant_polynomial_value_bound b xi F delta hbound p happrox
  have hconst : |(1-(n : ℝ)/(surfaceArea g n*truncationHeight d.length Q))*
      (Polynomial.X*p).eval (huangMultiplierA b)| ≤ F+huangMultiplierA b*delta := by
    rw [abs_mul,abs_of_nonneg hc.1]
    exact (mul_le_mul_of_nonneg_right hc.2 (abs_nonneg _)).trans (by simpa only [one_mul] using hv)
  have htri := spectral_orbital_triangle
    (exceptionalStatistic S b X (fun x => x*xi x))
    (smoothRemovedTrace A B W S RH g n (by unfold WP.Stable;omega) X b d.length Q (fun x => x*xi x))
    (actualRemovedTrace A B W g n (by unfold WP.Stable;omega) X b Q p d.length)
    (huangPrimitiveOrbital H X (huangPolynomialTest b (Polynomial.X*p)) ((Q : ℝ)*d.length))
    ((surfaceArea g n-(n : ℝ)/truncationHeight d.length Q)*identityTerm b p)
    ((n : ℝ)*parabolicTerm b p d.length Q)
    ((1-(n : ℝ)/(surfaceArea g n*truncationHeight d.length Q))*(Polynomial.X*p).eval (huangMultiplierA b)) heq
  nlinarith

/-- The actual finite-Q L1 transfer budget. The sole statistical input is
the ORIGINAL fixed-base orbital absolute moment. The degree is arbitrary
and fixed before any surface limit; no spectral limit/positivity field. -/
theorem actual_finite_Q_L1_transfer (b : HuangBump) (d : HuangPolynomialData G H A b)
    (xi : ℝ → ℝ) (hxi : ExceptionalTest xi) (U M : ℝ) (hU : 0 ≤ U) (hM : 0 ≤ M) :
    ∃ C c : ℝ, 1 ≤ C ∧ 0 < c ∧
      ∀ (g n Q : ℕ) (_hg : 3 ≤ g) (_hn : 1 ≤ n) (_hQ : 1 ≤ Q),
        (n : ℝ) ≤ U*(g : ℝ) →
        (∫ X : G.Moduli g n (fun _ => 0),
          |huangPrimitiveOrbital H X (huangConvolutionTest b 1) d.length| ∂wpProbability G g n) ≤ M*(g : ℝ) →
        ∀ (p : Polynomial ℝ) (delta : ℝ), 0 ≤ delta → (Polynomial.X*p).natDegree ≤ Q →
          (∀ x ∈ Icc 0 (huangMultiplierA b), |p.eval x-xi x| ≤ delta) →
          Integrable (fun X : G.Moduli g n (fun _ => 0) => exceptionalStatistic S b X (fun x => x*xi x))
            (wpProbability G g n) ∧
          Integrable (fun X : G.Moduli g n (fun _ => 0) =>
            huangPrimitiveOrbital H X (huangPolynomialTest b (Polynomial.X*p)) ((Q : ℝ)*d.length))
            (wpProbability G g n) ∧
          (∫ X : G.Moduli g n (fun _ => 0),
            |exceptionalStatistic S b X (fun x => x*xi x)/(g : ℝ)-
              huangPrimitiveOrbital H X (huangPolynomialTest b (Polynomial.X*p)) ((Q : ℝ)*d.length)/(g : ℝ)|
            ∂wpProbability G g n) ≤
              C*((1+(Q : ℝ)^2)*delta+exp (-c*(Q : ℝ))+1/(g : ℝ)) := by
  obtain ⟨eps,F,heps,heps4,hF,hbound,hwindow⟩ := MultiplierWindow.multiplier_test_window_proved b xi hxi
  have hwin : ∀ ell : ℝ, 0 < ell → ell < 1/4 → 1/4-eps < ell →
      exceptionalMultiplier b ell*xi (exceptionalMultiplier b ell)=0 :=
    fun ell hp hq hgap => (hwindow ell hp hq).2 hgap
  obtain ⟨C0,hC0,htrace⟩ := actual_trace_linear_Q_from_base_orbital G H A B W b d U M hU hM
  obtain ⟨Ct,hCt,hcount⟩ := actual_local_count_from_base_orbital G H A B W S RH b d U M (1/4-eps)
    hU hM (by linarith) (by linarith)
  obtain ⟨I,J,_K,hI,hJ,_hK,hscalar⟩ := deterministic_trace_scalars b d.length d.length_ge_one
    ⟨d.bound,d.bound_nonneg,d.convolution_tests⟩
  let alpha : ℝ := 4*Real.pi+2*Real.pi*U
  let a : ℝ := huangMultiplierA b
  let K : ℝ := C0+alpha*I+U*J+a
  let C : ℝ := K+F*Ct+F+1
  let c : ℝ := 2*sqrt eps*d.length
  have ha : 0 ≤ a := by dsimp [a];linarith [d.multiplier_gt_one]
  have hAlpha : 0 ≤ alpha := by dsimp [alpha];positivity
  have hK : 0 ≤ K := by dsimp [K];positivity
  have hCt0 : 0 ≤ Ct := by linarith
  have hC : 1 ≤ C := by dsimp [C];nlinarith [mul_nonneg hF hCt0]
  have hCK : K ≤ C := by dsimp [C];nlinarith [mul_nonneg hF hCt0]
  have hCFt : F*Ct ≤ C := by dsimp [C];linarith
  have hCF : F ≤ C := by dsimp [C];nlinarith [mul_nonneg hF hCt0]
  refine ⟨C,c,hC,by dsimp [c];exact mul_pos (mul_pos (by norm_num) (sqrt_pos.mpr heps)) (by linarith [d.length_ge_one]),?_⟩
  intro g n Q hg hn hQ hnU hbase p delta hdelta hdeg happrox
  let : IsProbabilityMeasure (wpProbability G g n) := positive_cusps_probability G g n (by unfold WP.Stable;omega) hn
  obtain ⟨hiTrace,hTrace⟩ := htrace g n Q hg hn hQ hnU hbase
  obtain ⟨hiCount,hCount⟩ := hcount g n hg hn hnU hbase
  have hiSmooth := (smooth_trace_expectation_comparison G H A B W S RH b d xi hxi g n Q hg hn hQ p hdeg delta hdelta happrox).1
  have hiStat := (expected_retained_trace_loss G H A B W S RH b d xi hxi eps F heps heps4 hF hbound hwin
    g n Q hg hn hQ hiCount hiSmooth).1
  have ht := polynomial_test_admissible b d.length d.bound (by linarith [d.length_ge_one])
    d.bound_nonneg d.convolution_tests (Polynomial.X*p) Q hdeg
  have hiOrb := A.orbital_integrable g n hg _ _ _ ht
  refine ⟨hiStat,hiOrb,?_⟩
  have hnorm := realPolynomialNorm_le_approx b (by linarith [d.multiplier_gt_one]) xi hxi p delta happrox
  have hscl := hscalar Q p hQ hdeg
  have hid : |identityTerm b p| ≤ I*delta := hscl.1.trans (mul_le_mul_of_nonneg_left hnorm hI)
  have hpar : |parabolicTerm b p d.length Q| ≤ J*(Q : ℝ)^2*delta :=
    hscl.2.1.trans (mul_le_mul_of_nonneg_left hnorm (by positivity))
  let e : ℝ := exp (-c*(Q : ℝ))
  let D0 : ℝ := ((alpha*I+U*J*(Q : ℝ)^2)*(g : ℝ))*delta+F+a*delta
  have he : 0 ≤ e := (exp_pos _).le
  have hpoint (X : G.Moduli g n (fun _ => 0)) := actual_pointwise_spectral_orbital_budget
    G H A B W S RH b d xi hxi eps F I J U heps heps4 hF hI hJ hU hbound hwin
    g n Q hg hn hQ hnU p delta hdelta hdeg happrox hid hpar X
  have hi1 := hiCount.const_mul (F*e)
  have hi2 := hiTrace.const_mul delta
  have hiMajor : Integrable (fun X : G.Moduli g n (fun _ => 0) =>
      F*e*(huangPositiveCount S X (1/4-eps) : ℝ)+
      delta*actualTrace A B W g n (by unfold WP.Stable;omega) X b Q 1 d.length+D0) (wpProbability G g n) :=
    (hi1.add hi2).add (integrable_const D0)
  have hiSum : Integrable (fun X : G.Moduli g n (fun _ => 0) =>
      F*e*(huangPositiveCount S X (1/4-eps) : ℝ)+
      delta*actualTrace A B W g n (by unfold WP.Stable;omega) X b Q 1 d.length) (wpProbability G g n) := hi1.add hi2
  have hEI : (∫ X : G.Moduli g n (fun _ => 0),
      |exceptionalStatistic S b X (fun x => x*xi x)-
        huangPrimitiveOrbital H X (huangPolynomialTest b (Polynomial.X*p)) ((Q : ℝ)*d.length)| ∂wpProbability G g n) ≤
      F*e*(Ct*(g : ℝ))+delta*(C0*(g : ℝ)*(1+(Q : ℝ)))+D0 := by
    calc
      _ ≤ ∫ X : G.Moduli g n (fun _ => 0), F*e*(huangPositiveCount S X (1/4-eps) : ℝ)+
          delta*actualTrace A B W g n (by unfold WP.Stable;omega) X b Q 1 d.length+D0 ∂wpProbability G g n := by
        apply integral_mono (hiStat.sub hiOrb).abs hiMajor
        intro X
        simpa only [Pi.sub_apply,D0,e,c,alpha,a,add_assoc] using hpoint X
      _ = F*e*huangExpectedPositiveCount G S g n (1/4-eps)+
          delta*(∫ X,actualTrace A B W g n (by unfold WP.Stable;omega) X b Q 1 d.length ∂wpProbability G g n)+D0 := by
        have hadd := integral_add hiSum (integrable_const D0)
        have hadd12 := integral_add hi1 hi2
        rw [hadd,hadd12]
        simp only [integral_const_mul,integral_const,probReal_univ,one_smul,huangExpectedPositiveCount]
      _ ≤ _ := add_le_add (add_le_add (mul_le_mul_of_nonneg_left hCount (mul_nonneg hF he))
        (mul_le_mul_of_nonneg_left hTrace hdelta)) le_rfl
  have hg3 : (3 : ℝ) ≤ g := by exact_mod_cast hg
  have hgpos : (0 : ℝ) < g := by linarith
  have hq1 : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hq2 : (Q : ℝ) ≤ (Q : ℝ)^2 := by nlinarith
  have hbb : 1 ≤ 1+(Q : ℝ)^2 := le_add_of_nonneg_right (sq_nonneg _)
  have hcoef : C0*(1+(Q : ℝ))+alpha*I+U*J*(Q : ℝ)^2 ≤
      (C0+alpha*I+U*J)*(1+(Q : ℝ)^2) := by
    nlinarith [mul_le_mul_of_nonneg_left hq2 (show 0 ≤ C0 by linarith),mul_nonneg hAlpha hI,mul_nonneg hU hJ]
  have hgb : 1 ≤ (g : ℝ)*(1+(Q : ℝ)^2) := by nlinarith
  have hadelta : a*delta ≤ a*((g : ℝ)*(1+(Q : ℝ)^2))*delta := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hgb ha) hdelta
  have hco := mul_le_mul_of_nonneg_right hcoef (mul_nonneg (Nat.cast_nonneg g) hdelta)
  have hE : (∫ X : G.Moduli g n (fun _ => 0),
      |exceptionalStatistic S b X (fun x => x*xi x)-
        huangPrimitiveOrbital H X (huangPolynomialTest b (Polynomial.X*p)) ((Q : ℝ)*d.length)| ∂wpProbability G g n) ≤
      K*(g : ℝ)*(1+(Q : ℝ)^2)*delta+(F*Ct)*(g : ℝ)*e+F := by
    dsimp only [D0] at hEI
    dsimp only [K]
    nlinarith
  have hE' : (∫ X : G.Moduli g n (fun _ => 0),
      |exceptionalStatistic S b X (fun x => x*xi x)-
        huangPrimitiveOrbital H X (huangPolynomialTest b (Polynomial.X*p)) ((Q : ℝ)*d.length)| ∂wpProbability G g n) ≤
      C*(g : ℝ)*(1+(Q : ℝ)^2)*delta+C*(g : ℝ)*e+C := by
    apply hE.trans
    have h1 := mul_le_mul_of_nonneg_right hCK (show 0 ≤ (g : ℝ)*(1+(Q : ℝ)^2)*delta by positivity)
    have h2 := mul_le_mul_of_nonneg_right hCFt (show 0 ≤ (g : ℝ)*e by positivity)
    simpa only [mul_assoc] using add_le_add (add_le_add h1 h2) hCF
  simp_rw [← sub_div,abs_div,abs_of_pos hgpos]
  rw [integral_div]
  apply (div_le_iff₀ hgpos).mpr
  have hright : C*((1+(Q : ℝ)^2)*delta+exp (-c*(Q : ℝ))+1/(g : ℝ))*(g : ℝ)=
      C*(g : ℝ)*(1+(Q : ℝ)^2)*delta+C*(g : ℝ)*e+C := by
    dsimp only [e]
    field_simp [ne_of_gt hgpos]
  rw [hright]
  exact hE'

open WP.V5.Local.BorderedSource

/-- Original smooth multiplier tests, includingpsi(a) nonzero. Both the
common normaldatum and the divisionpsi/x are internally produced. -/
theorem source_actual_smooth_multiplier_transfer
    (D : ClassicalBorderedWPSource W A.bordered) (b : HuangBump)
    (psi : ℝ → ℝ) (hpsi : ExceptionalTest psi) (U M : ℝ) (hU : 0 ≤ U) (hM : 0 ≤ M) :
    ∃ (d : HuangPolynomialData G H A b) (C c : ℝ), 1 ≤ C ∧ 0 < c ∧
      ∀ (g n Q : ℕ) (_hg : 3 ≤ g) (_hn : 1 ≤ n) (_hQ : 1 ≤ Q),
        (n : ℝ) ≤ U*(g : ℝ) →
        (∫ X : G.Moduli g n (fun _ => 0),
          |huangPrimitiveOrbital H X (huangConvolutionTest b 1) d.length| ∂wpProbability G g n) ≤ M*(g : ℝ) →
        ∀ (p : Polynomial ℝ) (delta : ℝ), 0 ≤ delta → (Polynomial.X*p).natDegree ≤ Q →
          (∀ x ∈ Icc 0 (huangMultiplierA b), |p.eval x-psi x/x| ≤ delta) →
          Integrable (fun X : G.Moduli g n (fun _ => 0) => exceptionalStatistic S b X psi)
            (wpProbability G g n) ∧
          Integrable (fun X : G.Moduli g n (fun _ => 0) =>
            huangPrimitiveOrbital H X (huangPolynomialTest b (Polynomial.X*p)) ((Q : ℝ)*d.length))
            (wpProbability G g n) ∧
          (∫ X : G.Moduli g n (fun _ => 0),
            |exceptionalStatistic S b X psi/(g : ℝ)-
              huangPrimitiveOrbital H X (huangPolynomialTest b (Polynomial.X*p)) ((Q : ℝ)*d.length)/(g : ℝ)|
            ∂wpProbability G g n) ≤
              C*((1+(Q : ℝ)^2)*delta+exp (-c*(Q : ℝ))+1/(g : ℝ)) := by
  obtain ⟨d⟩ := ActualSourcePolynomial.actual_source_polynomial_data G H A B W D b
  obtain ⟨C,c,hC,hc,hall⟩ := actual_finite_Q_L1_transfer G H A B W S RH b d
    (testQuotient psi) (testQuotient_exceptional psi hpsi) U M hU hM
  refine ⟨d,C,c,hC,hc,?_⟩
  intro g n Q hg hn hQ hnU hbase p delta hdelta hdeg happrox
  have h := hall g n Q hg hn hQ hnU hbase p delta hdelta hdeg happrox
  rw [testQuotient_cancel psi hpsi] at h
  exact h

end WP.V5.Spectral.PositiveDensityTransfer
