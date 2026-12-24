import Papers.WP.Proof.Spectral.Huang.CuspScaleTrace.Bounds
import Papers.WP.Proof.Spectral.Huang.PositiveDensityTransfer.FiniteQ

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
namespace WP.V5.Spectral.DenseTransfer
open WP.External WP.V5.Local.WPSource CriticalCountProof CriticalMeanProof DetectorProof
open PositiveDensityTrace DenseTrace SharpFirstMoment MeasureTheory Polynomial Real Set Filter
open scoped _root_.Topology
variable {P : PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
  (H : HyperbolicCurveGeometry.{u,v,w} G) (A : HuangCarrierGeometry G H)
  (B : WP.V5.Local.Joint.SourceBundle A.ambient A.complete_domain) (W : ClassicalWPSource B)
  (S : SpectralGeometry H) (RH : HuangSpectralRealization G H A S)
include G H A B W S RH

lemma actual_pointwise_spectral_orbital_on_cusp_scale (b : HuangBump) (d : HuangPolynomialData G H A b)
    (xi : ℝ → ℝ) (hxi : ExceptionalTest xi) (eps F I J : ℝ)
    (heps : 0 < eps) (heps4 : eps < 1/4) (hF : 0 ≤ F) (hI : 0 ≤ I) (hJ : 0 ≤ J)
    (hbound : ∀ x : ℝ, |x*xi x| ≤ F)
    (hwindow : ∀ ell : ℝ, 0 < ell → ell < 1/4 → 1/4-eps < ell →
      exceptionalMultiplier b ell*xi (exceptionalMultiplier b ell)=0)
    (g n Q : ℕ) (hg : 3 ≤ g) (hn : 1 ≤ n) (hQ : 1 ≤ Q)
    (hgn : g ≤ n) (p : Polynomial ℝ) (delta : ℝ) (hdelta : 0 ≤ delta)
    (hdeg : (Polynomial.X*p).natDegree ≤ Q)
    (happrox : ∀ x ∈ Icc 0 (huangMultiplierA b), |p.eval x-xi x| ≤ delta)
    (hid : |identityTerm b p| ≤ I*delta)
    (hpar : |parabolicTerm b p d.length Q| ≤ J*(Q : ℝ)^2*delta)
    (X : G.Moduli g n (fun _ => 0)) :
    |exceptionalStatistic S b X (fun x => x*xi x)-
      huangPrimitiveOrbital H X (huangPolynomialTest b (Polynomial.X*p)) ((Q : ℝ)*d.length)| ≤
      F*exp (-(2*sqrt eps*d.length)*(Q : ℝ))*(huangPositiveCount S X (1/4-eps) : ℝ)+
      delta*actualTrace A B W g n (by unfold WP.Stable;omega) X b Q 1 d.length+
      (((6*Real.pi)*I+J*(Q : ℝ)^2)*(n : ℝ))*delta+F+huangMultiplierA b*delta := by
  have hgpos : (0 : ℝ) < g := by exact_mod_cast (show 0 < g by omega)
  have hg0 : (g : ℝ) ≠ 0 := ne_of_gt hgpos
  have hgnR : (g : ℝ) ≤ n := by exact_mod_cast hgn
  have hnU : (n : ℝ) ≤ ((n : ℝ)/(g : ℝ))*(g : ℝ) := by
    rw [div_mul_cancel₀ _ hg0]
  have h := PositiveDensityTransfer.actual_pointwise_spectral_orbital_budget
    G H A B W S RH b d xi hxi eps F I J ((n : ℝ)/(g : ℝ))
    heps heps4 hF hI hJ (by positivity) hbound hwindow g n Q hg hn hQ hnU
    p delta hdelta hdeg happrox hid hpar X
  have he : (((4*Real.pi+2*Real.pi*((n : ℝ)/(g : ℝ)))*I+
      ((n : ℝ)/(g : ℝ))*J*(Q : ℝ)^2)*(g : ℝ)) =
      (4*Real.pi*(g : ℝ)+2*Real.pi*(n : ℝ))*I+(n : ℝ)*J*(Q : ℝ)^2 := by
    field_simp
  rw [he] at h
  have har : 4*Real.pi*(g : ℝ)+2*Real.pi*(n : ℝ) ≤ 6*Real.pi*(n : ℝ) := by
    nlinarith [mul_le_mul_of_nonneg_left hgnR (show (0 : ℝ) ≤ 4*Real.pi by positivity)]
  have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right har hI) hdelta
  nlinarith

theorem actual_finite_Q_L1_transfer_on_cusp_scale (b : HuangBump) (d : HuangPolynomialData G H A b)
    (xi : ℝ → ℝ) (hxi : ExceptionalTest xi) (M : ℝ) (hM : 0 ≤ M) :
    ∃ C c : ℝ, 1 ≤ C ∧ 0 < c ∧
      ∀ (g n Q : ℕ) (_hg : 3 ≤ g) (_hn : 1 ≤ n) (_hQ : 1 ≤ Q),
        g ≤ n →
        (∫ X : G.Moduli g n (fun _ => 0),
          |huangPrimitiveOrbital H X (huangConvolutionTest b 1) d.length| ∂wpProbability G g n) ≤ M*(n : ℝ) →
        ∀ (p : Polynomial ℝ) (delta : ℝ), 0 ≤ delta → (Polynomial.X*p).natDegree ≤ Q →
          (∀ x ∈ Icc 0 (huangMultiplierA b), |p.eval x-xi x| ≤ delta) →
          Integrable (fun X : G.Moduli g n (fun _ => 0) => exceptionalStatistic S b X (fun x => x*xi x))
            (wpProbability G g n) ∧
          Integrable (fun X : G.Moduli g n (fun _ => 0) =>
            huangPrimitiveOrbital H X (huangPolynomialTest b (Polynomial.X*p)) ((Q : ℝ)*d.length))
            (wpProbability G g n) ∧
          (∫ X : G.Moduli g n (fun _ => 0),
            |exceptionalStatistic S b X (fun x => x*xi x)/(n : ℝ)-
              huangPrimitiveOrbital H X (huangPolynomialTest b (Polynomial.X*p)) ((Q : ℝ)*d.length)/(n : ℝ)|
            ∂wpProbability G g n) ≤
              C*((1+(Q : ℝ)^2)*delta+exp (-c*(Q : ℝ))+1/(n : ℝ)) := by
  obtain ⟨eps,F,heps,heps4,hF,hbound,hwindow⟩ := MultiplierWindow.multiplier_test_window_proved b xi hxi
  have hwin : ∀ ell : ℝ, 0 < ell → ell < 1/4 → 1/4-eps < ell →
      exceptionalMultiplier b ell*xi (exceptionalMultiplier b ell)=0 :=
    fun ell hp hq hgap => (hwindow ell hp hq).2 hgap
  obtain ⟨C0,hC0,htrace⟩ := actual_trace_linear_Q_on_cusp_scale G H A B W b d M hM
  obtain ⟨Ct,hCt,hcount⟩ := actual_local_count_on_cusp_scale G H A B W S RH b d M (1/4-eps)
    hM (by linarith) (by linarith)
  obtain ⟨I,J,_K,hI,hJ,_hK,hscalar⟩ := deterministic_trace_scalars b d.length d.length_ge_one
    ⟨d.bound,d.bound_nonneg,d.convolution_tests⟩
  let alpha : ℝ := 6*Real.pi
  let a : ℝ := huangMultiplierA b
  let K : ℝ := C0+alpha*I+J+a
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
  intro g n Q hg hn hQ hgn hbase p delta hdelta hdeg happrox
  let : IsProbabilityMeasure (wpProbability G g n) := positive_cusps_probability G g n (by unfold WP.Stable;omega) hn
  obtain ⟨hiTrace,hTrace⟩ := htrace g n Q hg hn hQ hgn hbase
  obtain ⟨hiCount,hCount⟩ := hcount g n hg hn hgn hbase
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
  let D0 : ℝ := ((alpha*I+J*(Q : ℝ)^2)*(n : ℝ))*delta+F+a*delta
  have he : 0 ≤ e := (exp_pos _).le
  have hpoint (X : G.Moduli g n (fun _ => 0)) := actual_pointwise_spectral_orbital_on_cusp_scale
    G H A B W S RH b d xi hxi eps F I J heps heps4 hF hI hJ hbound hwin
    g n Q hg hn hQ hgn p delta hdelta hdeg happrox hid hpar X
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
      F*e*(Ct*(n : ℝ))+delta*(C0*(n : ℝ)*(1+(Q : ℝ)))+D0 := by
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
  have hg3 : (3 : ℝ) ≤ n := by exact_mod_cast (le_trans hg hgn)
  have hgpos : (0 : ℝ) < n := by linarith
  have hq1 : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hq2 : (Q : ℝ) ≤ (Q : ℝ)^2 := by nlinarith
  have hbb : 1 ≤ 1+(Q : ℝ)^2 := le_add_of_nonneg_right (sq_nonneg _)
  have hcoef : C0*(1+(Q : ℝ))+alpha*I+J*(Q : ℝ)^2 ≤
      (C0+alpha*I+J)*(1+(Q : ℝ)^2) := by
    nlinarith [mul_le_mul_of_nonneg_left hq2 (show 0 ≤ C0 by linarith),mul_nonneg hAlpha hI,hJ]
  have hgb : 1 ≤ (n : ℝ)*(1+(Q : ℝ)^2) := by nlinarith
  have hadelta : a*delta ≤ a*((n : ℝ)*(1+(Q : ℝ)^2))*delta := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hgb ha) hdelta
  have hco := mul_le_mul_of_nonneg_right hcoef (mul_nonneg (Nat.cast_nonneg n) hdelta)
  have hE : (∫ X : G.Moduli g n (fun _ => 0),
      |exceptionalStatistic S b X (fun x => x*xi x)-
        huangPrimitiveOrbital H X (huangPolynomialTest b (Polynomial.X*p)) ((Q : ℝ)*d.length)| ∂wpProbability G g n) ≤
      K*(n : ℝ)*(1+(Q : ℝ)^2)*delta+(F*Ct)*(n : ℝ)*e+F := by
    dsimp only [D0] at hEI
    dsimp only [K]
    have he : F*e*(Ct*(n : ℝ))+delta*(C0*(n : ℝ)*(1+(Q : ℝ)))+
        (((alpha*I+J*(Q : ℝ)^2)*(n : ℝ))*delta+F+a*delta) =
        (C0*(1+(Q : ℝ))+alpha*I+J*(Q : ℝ)^2)*((n : ℝ)*delta)+a*delta+
          (F*Ct)*(n : ℝ)*e+F := by ring
    rw [he] at hEI
    refine hEI.trans ?_
    calc
      _ ≤ ((C0+alpha*I+J)*(1+(Q : ℝ)^2))*((n : ℝ)*delta)+
          a*((n : ℝ)*(1+(Q : ℝ)^2))*delta+(F*Ct)*(n : ℝ)*e+F :=
        add_le_add (add_le_add (add_le_add hco hadelta) le_rfl) le_rfl
      _ = _ := by ring
  have hE' : (∫ X : G.Moduli g n (fun _ => 0),
      |exceptionalStatistic S b X (fun x => x*xi x)-
        huangPrimitiveOrbital H X (huangPolynomialTest b (Polynomial.X*p)) ((Q : ℝ)*d.length)| ∂wpProbability G g n) ≤
      C*(n : ℝ)*(1+(Q : ℝ)^2)*delta+C*(n : ℝ)*e+C := by
    apply hE.trans
    have h1 := mul_le_mul_of_nonneg_right hCK (show 0 ≤ (n : ℝ)*(1+(Q : ℝ)^2)*delta by positivity)
    have h2 := mul_le_mul_of_nonneg_right hCFt (show 0 ≤ (n : ℝ)*e by positivity)
    simpa only [mul_assoc] using add_le_add (add_le_add h1 h2) hCF
  simp_rw [← sub_div,abs_div,abs_of_pos hgpos]
  rw [integral_div]
  apply (div_le_iff₀ hgpos).mpr
  have hright : C*((1+(Q : ℝ)^2)*delta+exp (-c*(Q : ℝ))+1/(n : ℝ))*(n : ℝ)=
      C*(n : ℝ)*(1+(Q : ℝ)^2)*delta+C*(n : ℝ)*e+C := by
    dsimp only [e]
    field_simp [ne_of_gt hgpos]
  rw [hright]
  exact hE'

end WP.V5.Spectral.DenseTransfer
