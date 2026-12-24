import Papers.WP.Proof.Spectral.Huang.PositiveDensityBudgets.UniformTrace
import Papers.WP.Proof.Spectral.Huang.AmbientPositiveDensity.FiniteQ
import Papers.WP.Proof.Spectral.Huang.PositiveDensityLimit.SourceLimit
import Papers.WP.Proof.Spectral.Huang.ActualNonsimpleL2.Full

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
open WP.V5.Task2.CriticalMoving PositiveDensityLimit PositiveDensityTransfer
open Filter MeasureTheory Polynomial Real Set
open scoped _root_.Topology

lemma limsup_le_of_nonnegative_approximation (F:ℕ→ℝ)(r:ℝ)
 (hF:∀i,0≤F i)(h:∀e:ℝ,0<e→∀ᶠi in atTop,F i≤r+e):
 Filter.limsup F atTop≤r:=by
 have hco:=isCoboundedUnder_le_of_le atTop hF
 have hbd:atTop.IsBoundedUnder (·≤·) F:=⟨r+1,h 1 zero_lt_one⟩
 apply (limsup_le_iff' hco hbd).2
 intro y hy
 filter_upwards [h (y-r) (by linarith)] with i hi
 linarith

variable {P:PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
 {H:HyperbolicCurveGeometry.{u,v,w} G}
 (Top:MulticurveTopology.{u,v,w,z} G H)(MI:MirzakhaniIntegration G H Top)
 (A:AmbientRealization H)(AC:AmbientCurveCompatibility A Top)
 (B:SourceBundle A AC.complete_domain)(W:ClassicalWPSource B)
 (M:HuangBorderedModuliFamily.{u,v,w} G)(D:ClassicalBorderedWPSource W M)
 (S:SpectralGeometry H)(RH:AmbientSpectralRealization A S)
include Top MI A AC B W M D S RH

/-- Original fixed-degree transfer error. ONE C,c precede ALL positive
limiting densities and surface sequences eventually in the compact K.
The polynomial degree Q is fixed before the surface limit. -/
theorem compact_source_transfer_error
 (b:HuangBump)(L testBound:ℝ)(hL:1≤L)(hTestBound:0≤testBound)
 (hTest:∀j:ℕ,1≤j→HuangTest (huangConvolutionTest b j) ((j:ℝ)*L) testBound)
 (psi:ℝ→ℝ)(hpsi:ExceptionalTest psi)
 (K:Set ℝ)(hK:IsCompact K)(hpos:K⊆Ioi (0:ℝ)):
 ∃C c:ℝ,1≤C ∧0<c ∧∀gs ns:ℕ→ℕ,Tendsto gs atTop atTop→
 ∀lam:ℝ,0<lam→Tendsto (fun i=>(ns i:ℝ)/(gs i:ℝ)) atTop (𝓝 lam)→
 (∀ᶠi in atTop,(ns i:ℝ)/(gs i:ℝ)∈K)→
 ∀Q:ℕ,1≤Q→∀p:Polynomial ℝ,∀delta:ℝ,0≤delta→(Polynomial.X*p).natDegree≤Q→
 (∀x∈Icc 0 (huangMultiplierA b),|p.eval x-testQuotient psi x|≤delta)→
 (∀ᶠi in atTop,Integrable (fun X:G.Moduli (gs i) (ns i) (fun _=>0)=>
   exceptionalStatistic S b X psi/(gs i:ℝ)) (wpProbability G (gs i) (ns i))) ∧
 Filter.limsup (fun i=>∫X:G.Moduli (gs i) (ns i) (fun _=>0),
   |exceptionalStatistic S b X psi/(gs i:ℝ)-
     WP.V5.Stage1.PositiveFunctional.orbitalFunctional M lam
       (huangPolynomialTest b (Polynomial.X*p)) ((Q:ℝ)*L)|
       ∂wpProbability G (gs i) (ns i)) atTop≤
   C*((1+(Q:ℝ)^2)*delta+exp (-c*(Q:ℝ))):=by
 obtain ⟨a,U,ha,hU,hbox⟩:=compact_positive_bounds K hK hpos
 obtain ⟨M0,hM0,N,hN,hbase⟩:=uniform_base_moment Top MI A AC B W M D b L testBound hTest a U ha hU
 obtain ⟨C,c,hC,hc,hfinite⟩:=positive_finite_Q_L1_transfer G H A B W S RH b L testBound hL hTestBound hTest
   (testQuotient psi) (testQuotient_exceptional psi hpsi) U M0 hU hM0
 refine ⟨C,c,hC,hc,?_⟩
 intro gs ns hg lam hlam hd hKseq Q hQ p delta hdelta hdeg happ
 have ht:=polynomial_test_admissible b L testBound (by linarith [hL]) hTestBound hTest (Polynomial.X*p) Q hdeg
 have hwhole:=WP.V5.NonsimpleL2.original_full_orbital_l1 H Top MI A AC B W D.slices M D.native
   gs ns hg lam hlam hd (huangPolynomialTest b (Polynomial.X*p)) ((Q:ℝ)*L) _ ht
   (actual_polynomial_test_smooth b _)
 let value:=WP.V5.Stage1.PositiveFunctional.orbitalFunctional M lam
       (huangPolynomialTest b (Polynomial.X*p)) ((Q:ℝ)*L)
 let error:=C*((1+(Q:ℝ)^2)*delta+exp (-c*(Q:ℝ)))
 let Z:=fun (i:ℕ)(X:G.Moduli (gs i) (ns i) (fun _=>0))=>exceptionalStatistic S b X psi/(gs i:ℝ)
 let Y:=fun (i:ℕ)(X:G.Moduli (gs i) (ns i) (fun _=>0))=>
     huangPrimitiveOrbital H X (huangPolynomialTest b (Polynomial.X*p)) ((Q:ℝ)*L)/(gs i:ℝ)
 have hrem:Tendsto (fun i=>C/(gs i:ℝ)) atTop (𝓝 0):=
   (tendsto_natCast_atTop_atTop.comp hg).const_div_atTop C
 have hprob:=eventual_actual_wp_probability G gs ns hg lam hlam hd
 have happrox:∀eta:ℝ,0<eta→∀ᶠi in atTop,
   Integrable (Z i) (wpProbability G (gs i) (ns i)) ∧
   (∫X,|Z i X-value| ∂wpProbability G (gs i) (ns i))≤error+eta:=by
   apply eventual_constant_approximation (fun i=>wpProbability G (gs i) (ns i)) Z Y value error
     (fun i=>C/(gs i:ℝ)) hrem hwhole.2 ?_ hprob
   filter_upwards [hg.eventually_ge_atTop N,hKseq,hwhole.1] with i hi hKi hInt
   have hg3:3≤gs i:=hN.trans hi
   have hgp:0<(gs i:ℝ):=by exact_mod_cast (show 0<gs i by omega)
   have hb:=hbox _ hKi
   have hna:a*(gs i:ℝ)≤(ns i:ℝ):=(le_div_iff₀ hgp).mp hb.1
   have hnu:(ns i:ℝ)≤U*(gs i:ℝ):=(div_le_iff₀ hgp).mp hb.2
   have hB:=hbase (gs i) hi (ns i) hna hnu
   have hf:=hfinite (gs i) (ns i) Q hg3 hB.1 hQ hnu hB.2.1 hB.2.2 p delta hdelta hdeg happ
     ((hInt.mul_const (gs i:ℝ)).congr (Eventually.of_forall (fun X=>by
       dsimp only;field_simp [ne_of_gt hgp])))
   rw [testQuotient_cancel psi hpsi] at hf
   refine ⟨hf.1.div_const _,hf.2.1.div_const _,?_⟩
   have heq:C*((1+(Q:ℝ)^2)*delta+exp (-c*(Q:ℝ))+1/(gs i:ℝ))=error+C/(gs i:ℝ):=by
     dsimp only [error];ring
   rw [heq] at hf
   exact hf.2.2
 refine ⟨(happrox 1 zero_lt_one).mono (fun _ hi=>hi.1),?_⟩
 exact limsup_le_of_nonnegative_approximation _ error (fun _=>integral_nonneg (fun _=>abs_nonneg _))
   (fun eta heta=>(happrox eta heta).mono (fun _ hi=>hi.2))

end WP.V5.Spectral.PositiveTransferError
