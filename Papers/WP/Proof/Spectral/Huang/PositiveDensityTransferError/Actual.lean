import Papers.WP.Proof.Spectral.Huang.PositiveDensityTransferError.Source
import Papers.WP.Proof.Spectral.Huang.AmbientFullMultiplicity.Measure

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
namespace WP.V5.Spectral.PositiveTransferError
open WP WP.External WP.V5.Spectral WP.V5.AmbientSpectral
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open CriticalCountProof CriticalMeanProof DetectorProof AmbientPositive PositiveBudgets
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Wrappers
open PositiveDensityLimit PositiveDensityTransfer PositiveDensityRadon PhysicalEnergy
open Filter MeasureTheory Polynomial Real Set
open scoped _root_.Topology CompactlySupported
variable {P:PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
 {H:HyperbolicCurveGeometry.{u,v,w} G}
 (A:AmbientRealization H){hc:CompleteAmbient A}(B:SourceBundle A hc)(W:ClassicalWPSource B)
 (S:SpectralGeometry H)(RH:AmbientSpectralRealization A S)(hGraph:SourceGraphCertificates W)
include RH

/-- The original smooth multiplier statistic is the SAME actual closed
operator integral, with all positive complex multiplicities and energy 0
retained as a possible test value, not inserted as an eigenvalue. -/
lemma actual_multiplier_integral (b:HuangBump)(psi:MultiplierTest)
 (g n:ℕ)(hs:WP.Stable g n)(X:G.Moduli g n (fun _=>0)):
 (∫e:ActualOperator.LowEnergy,psi (energyToAboveOne b e)
   ∂ActualOperator.lowEnergyMeasure (sourceLift W g n hs X).group (hGraph g n hs X))=
 exceptionalStatistic S b X psi:=by
 let F:C_c(ActualOperator.LowEnergy,ℝ):=
   {toFun:=fun e=>psi (energyToAboveOne b e)
    continuous_toFun:=psi.continuous.comp (continuous_subtype_val.comp
      (energyToAboveOne_isClosedEmbedding b).continuous)
    hasCompactSupport':=(smoothRestriction psi).hasCompactSupport.comp_isClosedEmbedding
      (energyToAboveOne_isClosedEmbedding b)}
 change (∫e,F e ∂ActualOperator.lowEnergyMeasure (sourceLift W g n hs X).group (hGraph g n hs X))=_
 rw [WP.V5.AmbientMultiplicity.actual_integral_eq_original_energy_statistic S A RH B W hGraph]
 apply tsum_congr
 intro j
 unfold sourceEnergyTerm exceptionalTerm
 cases he:S.positiveEigenvalue X j with
 | none=>rfl
 | some e=>
   change (if h:0<e ∧e<1/4 then F ⟨e,h.1.le,h.2⟩ else 0)=
     (if 0<e ∧e<1/4 then psi (exceptionalMultiplier b e) else 0)
   split_ifs with h
   · rfl
   · rfl

variable (Top:MulticurveTopology.{u,v,w,z} G H)(MI:MirzakhaniIntegration G H Top)
 (AC:AmbientCurveCompatibility A Top)
 (B0:SourceBundle A AC.complete_domain)(W0:ClassicalWPSource B0)
 (M:HuangBorderedModuliFamily.{u,v,w} G)(D:ClassicalBorderedWPSource W0 M)
 (hGraph0:SourceGraphCertificates W0)
include Top MI AC B0 W0 M D S RH hGraph0
omit B W hGraph in
/-- Literal original positive-density transfer bound V.7, for any genuine
polynomial approximation. C,c precede ALL limiting densities and surface
sequences inside K; each Q is fixed before the genus limit. -/
theorem compact_actual_transfer_error
 (b:HuangBump)(L testBound:ℝ)(hL:1≤L)(hTestBound:0≤testBound)
 (hTest:∀j:ℕ,1≤j→HuangTest (huangConvolutionTest b j) ((j:ℝ)*L) testBound)
 (psi:MultiplierTest)(K:Set ℝ)(hK:IsCompact K)(hpos:K⊆Ioi (0:ℝ)):
 ∃C c:ℝ,1≤C ∧0<c ∧∀gs ns:ℕ→ℕ,Tendsto gs atTop atTop→
 ∀lam:ℝ,0<lam→Tendsto (fun i=>(ns i:ℝ)/(gs i:ℝ)) atTop (𝓝 lam)→
 (∀ᶠi in atTop,(ns i:ℝ)/(gs i:ℝ)∈K)→∀hs:∀i,WP.Stable (gs i) (ns i),
 ∀Q:ℕ,1≤Q→∀p:Polynomial ℝ,∀delta:ℝ,0≤delta→(Polynomial.X*p).natDegree≤Q→
 (∀x∈Icc 0 (huangMultiplierA b),|p.eval x-testQuotient psi x|≤delta)→
 (∀ᶠi in atTop,Integrable (fun X:G.Moduli (gs i) (ns i) (fun _=>0)=>
   (∫e:ActualOperator.LowEnergy,psi (energyToAboveOne b e)
     ∂ActualOperator.lowEnergyMeasure (sourceLift W0 (gs i) (ns i) (hs i) X).group
       (hGraph0 (gs i) (ns i) (hs i) X))/(gs i:ℝ)) (wpProbability G (gs i) (ns i))) ∧
 Filter.limsup (fun i=>∫X:G.Moduli (gs i) (ns i) (fun _=>0),
   |(∫e:ActualOperator.LowEnergy,psi (energyToAboveOne b e)
     ∂ActualOperator.lowEnergyMeasure (sourceLift W0 (gs i) (ns i) (hs i) X).group
       (hGraph0 (gs i) (ns i) (hs i) X))/(gs i:ℝ)-
     WP.V5.Stage1.PositiveFunctional.orbitalFunctional M lam
       (huangPolynomialTest b (Polynomial.X*p)) ((Q:ℝ)*L)|
       ∂wpProbability G (gs i) (ns i)) atTop≤
   C*((1+(Q:ℝ)^2)*delta+exp (-c*(Q:ℝ))):=by
 obtain ⟨C,c,hC,hc,h⟩:=compact_source_transfer_error Top MI A AC B0 W0 M D S RH
   b L testBound hL hTestBound hTest psi (multiplier_test_exceptional psi) K hK hpos
 refine ⟨C,c,hC,hc,?_⟩
 intro gs ns hg lam hlam hd hKseq hs Q hQ p delta hdelta hdeg happ
 simpa only [actual_multiplier_integral A B0 W0 S RH hGraph0] using
   h gs ns hg lam hlam hd hKseq Q hQ p delta hdelta hdeg happ

omit B W hGraph in
/-- The exact paper smooth approximants and their certified uniform error
e_Q. In particular Q>=1 is fixed before the genus limsup. -/
theorem compact_actual_smooth_transfer_error
 (b:HuangBump)(L testBound:ℝ)(hL:1≤L)(hTestBound:0≤testBound)
 (hTest:∀j:ℕ,1≤j→HuangTest (huangConvolutionTest b j) ((j:ℝ)*L) testBound)
 (psi:MultiplierTest)(K:Set ℝ)(hK:IsCompact K)(hpos:K⊆Ioi (0:ℝ)):
 ∃C c:ℝ,1≤C ∧0<c ∧∀gs ns:ℕ→ℕ,Tendsto gs atTop atTop→
 ∀lam:ℝ,0<lam→Tendsto (fun i=>(ns i:ℝ)/(gs i:ℝ)) atTop (𝓝 lam)→
 (∀ᶠi in atTop,(ns i:ℝ)/(gs i:ℝ)∈K)→∀hs:∀i,WP.Stable (gs i) (ns i),
 ∀Q:ℕ,1≤Q→
 (∀ᶠi in atTop,Integrable (fun X:G.Moduli (gs i) (ns i) (fun _=>0)=>
   (∫e:ActualOperator.LowEnergy,psi (energyToAboveOne b e)
     ∂ActualOperator.lowEnergyMeasure (sourceLift W0 (gs i) (ns i) (hs i) X).group
       (hGraph0 (gs i) (ns i) (hs i) X))/(gs i:ℝ)) (wpProbability G (gs i) (ns i))) ∧
 Filter.limsup (fun i=>∫X:G.Moduli (gs i) (ns i) (fun _=>0),
   |(∫e:ActualOperator.LowEnergy,psi (energyToAboveOne b e)
     ∂ActualOperator.lowEnergyMeasure (sourceLift W0 (gs i) (ns i) (hs i) X).group
       (hGraph0 (gs i) (ns i) (hs i) X))/(gs i:ℝ)-
     WP.V5.Stage1.PositiveFunctional.orbitalFunctional M lam
       (huangPolynomialTest b (Polynomial.X*shiftedChebyshevTruncation (huangMultiplierA b) (testQuotient psi) Q)) ((Q:ℝ)*L)|
       ∂wpProbability G (gs i) (ns i)) atTop≤
   C*((1+(Q:ℝ)^2)*SmoothCertificate.error (huangMultiplierA b) (testQuotient psi) 0 Q+exp (-c*(Q:ℝ))):=by
 obtain ⟨C,c,hC,hc,h⟩:=compact_actual_transfer_error A S RH Top MI AC B0 W0 M D hGraph0
   b L testBound hL hTestBound hTest psi K hK hpos
 refine ⟨C,c,hC,hc,?_⟩
 intro gs ns hg lam hlam hd hKseq hs Q hQ
 have hxi:=testQuotient_exceptional psi (multiplier_test_exceptional psi)
 have ha:0<huangMultiplierA b:=by linarith [bump_multiplier_gt_one b]
 exact h gs ns hg lam hlam hd hKseq hs Q hQ _ _
   (SmoothCertificate.error_nonneg _ ha.le _ hxi.1 0 Q)
   (SmoothCertificate.times_X_natDegree _ _ Q hQ)
   (SmoothCertificate.error_sup _ _ hxi.1 Q)

omit B W hGraph in
/-- Uniform on limiting densities in K: the approaching sequence need not
stay inside K. An enlarged fixed positive interval supplies the constants. -/
theorem compact_actual_spectral_transfer_error
 (b:HuangBump)(L testBound:ℝ)(hL:1≤L)(hTestBound:0≤testBound)
 (hTest:∀j:ℕ,1≤j→HuangTest (huangConvolutionTest b j) ((j:ℝ)*L) testBound)
 (psi:MultiplierTest)(K:Set ℝ)(hK:IsCompact K)(hpos:K⊆Ioi (0:ℝ)):
 ∃C c:ℝ,1≤C ∧0<c ∧∀gs ns:ℕ→ℕ,Tendsto gs atTop atTop→
 ∀lam:ℝ,lam∈K→Tendsto (fun i=>(ns i:ℝ)/(gs i:ℝ)) atTop (𝓝 lam)→
 ∀hs:∀i,WP.Stable (gs i) (ns i),
 ∀Q:ℕ,1≤Q→
 (∀ᶠi in atTop,Integrable (fun X:G.Moduli (gs i) (ns i) (fun _=>0)=>
   (∫e:ActualOperator.LowEnergy,psi (energyToAboveOne b e)
     ∂ActualOperator.lowEnergyMeasure (sourceLift W0 (gs i) (ns i) (hs i) X).group
       (hGraph0 (gs i) (ns i) (hs i) X))/(gs i:ℝ)) (wpProbability G (gs i) (ns i))) ∧
 Filter.limsup (fun i=>∫X:G.Moduli (gs i) (ns i) (fun _=>0),
   |(∫e:ActualOperator.LowEnergy,psi (energyToAboveOne b e)
     ∂ActualOperator.lowEnergyMeasure (sourceLift W0 (gs i) (ns i) (hs i) X).group
       (hGraph0 (gs i) (ns i) (hs i) X))/(gs i:ℝ)-
     WP.V5.Stage1.PositiveFunctional.orbitalFunctional M lam
       (huangPolynomialTest b (Polynomial.X*shiftedChebyshevTruncation (huangMultiplierA b) (testQuotient psi) Q)) ((Q:ℝ)*L)|
       ∂wpProbability G (gs i) (ns i)) atTop≤
   C*((1+(Q:ℝ)^2)*SmoothCertificate.error (huangMultiplierA b) (testQuotient psi) 0 Q+exp (-c*(Q:ℝ))):=by
 obtain ⟨a,U,ha,hU,hbox⟩:=compact_positive_bounds K hK hpos
 have hK':Icc (a/2) (U+1)⊆Ioi (0:ℝ):=by
   intro x hx
   change 0<x
   linarith [hx.1]
 obtain ⟨C,c,hC,hc,h⟩:=compact_actual_smooth_transfer_error A S RH Top MI AC B0 W0 M D hGraph0
   b L testBound hL hTestBound hTest psi (Icc (a/2) (U+1)) isCompact_Icc hK'
 refine ⟨C,c,hC,hc,?_⟩
 intro gs ns hg lam hlam hd hs Q hQ
 have hb:=hbox lam hlam
 have hp:0<lam:=hpos hlam
 have hl:∀ᶠi in atTop,a/2<(ns i:ℝ)/(gs i:ℝ):=(tendsto_order.mp hd).1 (a/2) (by linarith [hb.1])
 have hu:∀ᶠi in atTop,(ns i:ℝ)/(gs i:ℝ)<U+1:=(tendsto_order.mp hd).2 (U+1) (by linarith [hb.2])
 have hseq:∀ᶠi in atTop,(ns i:ℝ)/(gs i:ℝ)∈Icc (a/2) (U+1):=by
   filter_upwards [hl,hu] with i hli hui
   exact ⟨hli.le,hui.le⟩
 exact h gs ns hg lam hp hd hseq hs Q hQ

end WP.V5.Spectral.PositiveTransferError
