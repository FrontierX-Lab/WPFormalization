import Papers.WP.Proof.Spectral.Huang.AmbientFiniteQ.FiniteQ
import Papers.WP.Proof.Spectral.Huang.AllGenusOrbitalMean.Moment

/-! Actual all-genus finite-Q transfer. BOTH orbital integrability and the
base moment are proved from the original full orbital first mean. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
open Set Filter MeasureTheory
open scoped Topology
namespace WP.V5.AmbientFiniteQ
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Spectral WP.V5.AmbientSpectral
open CriticalCountProof CriticalMeanProof DetectorProof

theorem actual_cusp_finite_Q_transfer_arbitrary_genera
 {P:PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
 {H:HyperbolicCurveGeometry.{u,v,w} G}(A:AmbientRealization H) {hc:CompleteAmbient A}
 (B:SourceBundle A hc)(W:ClassicalWPSource B)
 (Slices:ClassicalBorderedSlices W)(M:HuangBorderedModuliFamily.{u,v,w} G)
 (N:NativeBorderedFamilySource Slices M)
 (Top:MulticurveTopology.{u,v,w,z} G H)(MI:MirzakhaniIntegration G H Top)
 (AC:AmbientCurveCompatibility A Top)
 (S:SpectralGeometry H)(RH:AmbientSpectralRealization A S)
 (gs ns:ℕ→ℕ)(hn:Tendsto ns atTop atTop)
 (hr:Tendsto (fun i=>(gs i:ℝ)/(ns i:ℝ)) atTop (𝓝 0))
 (b:HuangBump)(L testBound:ℝ)(hL:1 ≤ L)(hTestBound:0 ≤ testBound)
    (hTest:∀j:ℕ,1 ≤ j→HuangTest (huangConvolutionTest b j) ((j:ℝ)*L) testBound)(xi:ℝ→ℝ)(hxi:ExceptionalTest xi):
 ∃C c:ℝ,1 ≤ C ∧ 0 < c ∧ ∀Q:ℕ,1 ≤ Q →
   ∀(p:Polynomial ℝ)(delta:ℝ),0 ≤ delta →(Polynomial.X*p).natDegree ≤ Q →
   (∀x∈Icc 0 (huangMultiplierA b),|p.eval x-xi x| ≤ delta) →
   ∀ᶠi in atTop,
   Integrable (fun X:G.Moduli (gs i) (ns i) (fun _=>0)=>
     exceptionalStatistic S b X (fun x=>x*xi x)/(ns i:ℝ)) (wpProbability G (gs i) (ns i)) ∧
   Integrable (fun X:G.Moduli (gs i) (ns i) (fun _=>0)=>
     huangPrimitiveOrbital H X (huangPolynomialTest b (Polynomial.X*p)) ((Q:ℝ)*L)/(ns i:ℝ))
     (wpProbability G (gs i) (ns i)) ∧
   (∫X:G.Moduli (gs i) (ns i) (fun _=>0),
     |exceptionalStatistic S b X (fun x=>x*xi x)/(ns i:ℝ)-
       huangPrimitiveOrbital H X (huangPolynomialTest b (Polynomial.X*p)) ((Q:ℝ)*L)/(ns i:ℝ)|
       ∂wpProbability G (gs i) (ns i)) ≤
     C*((1+(Q:ℝ)^2)*delta+Real.exp (-c*(Q:ℝ))+1/(ns i:ℝ)):=by
 have ht:HuangTest (huangConvolutionTest b 1) L testBound:=by
   simpa only [Nat.cast_one,one_mul] using hTest 1 le_rfl
 obtain ⟨M0,hM0,hBase⟩:=WP.V5.AllGenusOrbital.original_full_orbital_cusp_absolute_moment
   H Top MI A AC B W Slices M N gs ns hn hr _ _ _ ht
 obtain ⟨C,c,hC,hc,hQ⟩:=actual_finite_Q_all_genus G H A B W S RH b L testBound hL hTestBound hTest xi hxi M0 hM0.le
 refine ⟨C,c,hC,hc,?_⟩
 intro Q hQpos p delta hdelta hdeg happrox
 have htPoly:=polynomial_test_admissible b L testBound (by linarith [hL])
   hTestBound hTest (Polynomial.X*p) Q hdeg
 have hiPoly:=(WP.V5.AllGenusOrbital.original_full_orbital_cusp_first_mean
   H Top MI A AC B W Slices M N gs ns hn hr _ _ _ htPoly).1
 filter_upwards [hBase,hiPoly,hn.eventually_ge_atTop 3,
   (tendsto_order.mp hr).2 1 zero_lt_one] with i hi hpi hni hri
 have hnp:0 < (ns i:ℝ):=by exact_mod_cast (show 0 < ns i by omega)
 have hgn:gs i ≤ ns i:=by
   exact_mod_cast (div_le_one hnp).mp hri.le
 have hpiRaw:Integrable (fun X:G.Moduli (gs i) (ns i) (fun _=>0)=>
   huangPrimitiveOrbital H X (huangPolynomialTest b (Polynomial.X*p)) ((Q:ℝ)*L))
   (wpProbability G (gs i) (ns i)):=by
   apply (hpi.mul_const (ns i:ℝ)).congr
   exact Eventually.of_forall (fun X=>by dsimp only;field_simp)
 have hh:=hQ (gs i) (ns i) Q hni hQpos hgn hi.1 hi.2 p delta hdelta hdeg happrox hpiRaw
 exact ⟨hh.1.div_const _,hh.2.1.div_const _,hh.2.2⟩

/-- The normal common convolution cutoff and amplitude are constructed from
the actual bump; even these auxiliary data are not extra input premises. -/
theorem exists_actual_cusp_finite_Q_transfer_arbitrary_genera
 {P:PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
 {H:HyperbolicCurveGeometry.{u,v,w} G}(A:AmbientRealization H) {hc:CompleteAmbient A}
 (B:SourceBundle A hc)(W:ClassicalWPSource B)
 (Slices:ClassicalBorderedSlices W)(M:HuangBorderedModuliFamily.{u,v,w} G)
 (N:NativeBorderedFamilySource Slices M)
 (Top:MulticurveTopology.{u,v,w,z} G H)(MI:MirzakhaniIntegration G H Top)
 (AC:AmbientCurveCompatibility A Top)
 (S:SpectralGeometry H)(RH:AmbientSpectralRealization A S)
 (gs ns:ℕ→ℕ)(hn:Tendsto ns atTop atTop)
 (hr:Tendsto (fun i=>(gs i:ℝ)/(ns i:ℝ)) atTop (𝓝 0))
 (b:HuangBump):
 ∃L testBound:ℝ,1 ≤ L ∧ 0 ≤ testBound ∧
   (∀j:ℕ,1 ≤ j→HuangTest (huangConvolutionTest b j) ((j:ℝ)*L) testBound) ∧
   ∀(xi:ℝ→ℝ),ExceptionalTest xi →
 ∃C c:ℝ,1 ≤ C ∧ 0 < c ∧ ∀Q:ℕ,1 ≤ Q →
   ∀(p:Polynomial ℝ)(delta:ℝ),0 ≤ delta →(Polynomial.X*p).natDegree ≤ Q →
   (∀x∈Icc 0 (huangMultiplierA b),|p.eval x-xi x| ≤ delta) →
   ∀ᶠi in atTop,
   Integrable (fun X:G.Moduli (gs i) (ns i) (fun _=>0)=>
     exceptionalStatistic S b X (fun x=>x*xi x)/(ns i:ℝ)) (wpProbability G (gs i) (ns i)) ∧
   Integrable (fun X:G.Moduli (gs i) (ns i) (fun _=>0)=>
     huangPrimitiveOrbital H X (huangPolynomialTest b (Polynomial.X*p)) ((Q:ℝ)*L)/(ns i:ℝ))
     (wpProbability G (gs i) (ns i)) ∧
   (∫X:G.Moduli (gs i) (ns i) (fun _=>0),
     |exceptionalStatistic S b X (fun x=>x*xi x)/(ns i:ℝ)-
       huangPrimitiveOrbital H X (huangPolynomialTest b (Polynomial.X*p)) ((Q:ℝ)*L)/(ns i:ℝ)|
       ∂wpProbability G (gs i) (ns i)) ≤
     C*((1+(Q:ℝ)^2)*delta+Real.exp (-c*(Q:ℝ))+1/(ns i:ℝ)) :=by
 obtain ⟨L,testBound,hL,hTestBound,_ha,hTest⟩:=actual_bump_tests b
 refine ⟨L,testBound,hL,hTestBound,hTest,?_⟩
 intro xi hxi
 exact actual_cusp_finite_Q_transfer_arbitrary_genera A B W Slices M N Top MI AC S RH
   gs ns hn hr b L testBound hL hTestBound hTest xi hxi

end WP.V5.AmbientFiniteQ
