import Papers.WP.Proof.Spectral.Huang.MeanSource.ActualResponse.MeasurePart
import Papers.WP.Proof.Spectral.Huang.MeanSource.ActualResponse.JetPart
import Papers.WP.Proof.Spectral.Huang.MeanSource.ActualResponse.Cutoff
import Papers.WP.Proof.External.Classical.HuangActualFixedThreeRadon
import Papers.WP.Proof.External.Classical.HuangBinomialJetDecay
import Papers.WP.Proof.External.Classical.HuangBinomialScalar
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Order.LiminfLimsup

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency.types false
universe u v w
namespace WP.V5.Spectral.ActualResponse
open WP.External CriticalCountProof CriticalMeanProof CriticalMeanSource ActualTraceReview
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open Set MeasureTheory Real Polynomial Filter Finset
open WP.V5.Task2.CriticalMoving
open scoped _root_.Topology

/-- Fixed-cusp detector response: the high piece is controlled by
positive local mass, the low piece by finite-order jets, with finite degree
prefix retained. No response or desired error estimate is a premise. -/
theorem actual_fixed_detector_response_of_radon {P:WP.PsiTheory}
    (G:WeilPeterssonGeometry.{u,v} P) (H:HyperbolicCurveGeometry.{u,v,w} G)
    (A:HuangCarrierGeometry G H)
    (B:SourceBundle A.ambient A.complete_domain) (W:ClassicalWPSource B)
    (D:ClassicalBorderedWPSource W A.bordered) (b:HuangBump)
    (E:ActualWeightedExtension G H A b) (n:ℕ) (hn:1≤n)
    (μ:Measure AboveOne) [IsLocallyFiniteMeasure μ]
    (hsupp:μ {x|huangMultiplierA b<x.val}=0)
    (hrep:∀ ξ:ℝ→ℝ,ExceptionalTest ξ →
      Integrable (fun x:AboveOne=>x.val*ξ x.val) μ ∧
        E.functional n ξ=∫ x:AboveOne,x.val*ξ x.val ∂μ)
    (ε:ℝ) (hε:0<ε) (hεq:ε<1/4) :
    ∃ C:ℝ,0<C ∧ ∀ Q:ℕ,detectorWindowDegree b ε≤Q →
      |E.functional n (fun x=>(detectorQuotient (huangMultiplierA b) (detectorTheta b ε) Q).eval x)|≤C := by
  have hEN:=E.normConstant_nonneg
  let a:=huangMultiplierA b
  let theta:=detectorTheta b ε
  let q:ℕ→Polynomial ℝ := fun Q=>detectorQuotient a theta Q
  have ha1:1<a := bump_multiplier_gt_one b
  have ha0:0<a := by linarith
  obtain ⟨hbeta,_hbetaa,_htheta,htheta1,_hkappa,_hC0,hpoly⟩ := Classical.binomial_scalar b ε hε hεq
  have hat:a*theta=(1+detectorBeta b ε)/2 := by
    change a*((1+detectorBeta b ε)/(2*a))=(1+detectorBeta b ε)/2
    field_simp [ne_of_gt ha0]
  have htrans:1<a*theta := by rw [hat];linarith
  have htransa:a*theta<a := by nlinarith
  have htheta:1/a<theta := (div_lt_iff₀ ha0).mpr (by simpa only [one_mul,mul_comm] using htrans)
  let r0:ℝ := (3+a*theta)/4
  let r1:ℝ := (1+a*theta)/2
  let R:ℝ := (1+3*(a*theta))/4
  have hr0:1<r0 := by dsimp [r0];linarith
  have hr01:r0<r1 := by dsimp [r0,r1];linarith
  have hr1R:r1<R := by dsimp [r1,R];linarith
  have hr1a:r1<a := by dsimp [r1];linarith
  have hR0:0<R := by dsimp [R];linarith
  have hRt:R<a*theta := by dsimp [R];linarith
  obtain ⟨χ,hχ,hχbound,hχzero,hχone⟩ := exists_exceptional_cutoff a r0 r1 hr0 hr01 hr1a
  let m:=2*E.exponent+2
  let K:ℝ := (2:ℝ)^m*compactDerivativeNorm a m (fun x=>1-χ x)
  have hK:0≤K := by
    have hh:=SmoothCertificate.norm_nonneg a ha0.le m (fun x=>1-χ x) (contDiff_const.sub hχ.1)
    dsimp [K]
    positivity
  obtain ⟨Cj,γ,hCj,hγ,Q0,_hQ0,hjets⟩ := Classical.binomial_below_transition_jets
    a theta ha1 htheta htheta1 m R hR0 hRt
  let z:ℕ→ℝ := fun Q=>Cj*(Q:ℝ)^(2*m)*exp (-γ*Q)
  have hz0(Q:ℕ):0≤z Q := by dsimp [z];positivity
  have hzlim:Tendsto z atTop (𝓝 0) := by
    have hh := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((2*m:ℕ):ℝ) γ hγ).comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))
    simpa only [z,Function.comp_apply,Real.rpow_natCast,mul_zero,mul_assoc] using hh.const_mul Cj
  obtain ⟨M,hM⟩ := hzlim.bddAbove_range
  let Z:=max M 0
  have hZ:0≤Z := le_max_right _ _
  have hz(Q:ℕ):z Q≤Z := (hM ⟨Q,rfl⟩).trans (le_max_left _ _)
  let mass:ℝ := (μ {x:AboveOne|r0≤x.val ∧ x.val≤a}).toReal
  have hmass : 0 ≤ mass := ENNReal.toReal_nonneg
  let finiteCost:ℝ := ∑ Q∈range Q0,|E.functional n (fun x=>(q Q).eval x)|
  have hfinite:0≤finiteCost := sum_nonneg (fun _ _=>abs_nonneg _)
  let total:ℝ := mass+E.normConstant*(n+1:ℝ)^2*K*Z+finiteCost+1
  have htotal:0<total := by
    have he:=E.normConstant_nonneg
    dsimp [total]
    positivity
  refine ⟨total,htotal,?_⟩
  intro Q hQ
  change |E.functional n (fun x=>(q Q).eval x)|≤total
  by_cases hlarge:Q0≤Q
  · have hlow := cutoff_low_jet_bound a R r1 ha0.le hr1R χ hχ.1 hχone m (q Q) (z Q) (hz0 Q)
      (hjets Q hlarge)
    have hl := actual_extension_jet_bound G H A B W D b E n hn
      (fun x=>(1-χ x)*(q Q).eval x)
      ((contDiff_const.sub hχ.1).mul (by simpa using (q Q).contDiff_aeval (𝕜:=ℝ) (⊤:ℕ∞)))
      (K*z Q) hlow
    have hh : |E.functional n (fun x=>χ x*(q Q).eval x)|≤ mass := by
      apply actual_cutoff_measure_bound E n μ hsupp hrep r0 hr0 χ hχ hχbound hχzero (q Q)
      intro x hx
      have hprops:=hpoly Q hQ
      have hid := congrArg (fun p:Polynomial ℝ=>p.eval x)
        (X_mul_detectorQuotient a theta Q hprops.1)
      simp only [Polynomial.eval_mul,Polynomial.eval_X] at hid
      change 0≤x*(q Q).eval x ∧ x*(q Q).eval x≤1
      rw [hid]
      exact hprops.2.2.2.2.2.1 x hx
    have hpcont:ContDiff ℝ (⊤:ℕ∞) (fun x=>(q Q).eval x) := by
      simpa using (q Q).contDiff_aeval (𝕜:=ℝ) (⊤:ℕ∞)
    have he:=actual_extension_sub G H A B W D b E n hn
      (fun x=>(q Q).eval x) (fun x=>χ x*(q Q).eval x) hpcont (hχ.1.mul hpcont)
    have hfun : (fun x=>(q Q).eval x-χ x*(q Q).eval x)=(fun x=>(1-χ x)*(q Q).eval x) := by funext x;ring
    rw [hfun] at he
    have hsplit:E.functional n (fun x=>(q Q).eval x)=
        E.functional n (fun x=>χ x*(q Q).eval x)+E.functional n (fun x=>(1-χ x)*(q Q).eval x) := by linarith
    rw [hsplit]
    calc
      _ ≤ |E.functional n (fun x=>χ x*(q Q).eval x)|+|E.functional n (fun x=>(1-χ x)*(q Q).eval x)| := abs_add_le _ _
      _ ≤ mass+E.normConstant*(n+1:ℝ)^2*(K*z Q) := add_le_add hh hl
      _ ≤ mass+E.normConstant*(n+1:ℝ)^2*(K*Z) := by
        gcongr
        exact hz Q
      _ ≤ total := by dsimp [total];nlinarith
  · have hQQ:Q∈range Q0 := mem_range.mpr (lt_of_not_ge hlarge)
    have hh:|E.functional n (fun x=>(q Q).eval x)|≤finiteCost := by
      dsimp only [finiteCost]
      exact single_le_sum (fun i _=>abs_nonneg (E.functional n (fun x=>(q i).eval x))) hQQ
    exact hh.trans (by
      have hp : 0≤E.normConstant*(n+1:ℝ)^2*K*Z := by positivity
      dsimp [total]
      linarith)

/-- The original three-cusp response retains its source theorem type. -/
theorem actual_fixed_detector_response {P:WP.PsiTheory}
    (G:WeilPeterssonGeometry.{u,v} P) (H:HyperbolicCurveGeometry.{u,v,w} G)
    (A:HuangCarrierGeometry G H)
    (B:SourceBundle A.ambient A.complete_domain) (W:ClassicalWPSource B)
    (D:ClassicalBorderedWPSource W A.bordered) (b:HuangBump)
    (E:ActualWeightedExtension G H A b) (n:ℕ) (hn:n∈Finset.Icc 1 3)
    (ε:ℝ) (hε:0<ε) (hεq:ε<1/4) :
    ∃ C:ℝ,0<C ∧ ∀ Q:ℕ,detectorWindowDegree b ε≤Q →
      |E.functional n (fun x=>(detectorQuotient (huangMultiplierA b) (detectorTheta b ε) Q).eval x)|≤C := by
  obtain ⟨μ,hLoc,_hReg,hSupp,hRep⟩ := Classical.actual_source_fixed_three_exceptional_measures
    G H A B W D b E n hn
  let : IsLocallyFiniteMeasure μ := hLoc
  exact actual_fixed_detector_response_of_radon G H A B W D b E n (mem_Icc.mp hn).1
    μ hSupp hRep ε hε hεq

end WP.V5.Spectral.ActualResponse
