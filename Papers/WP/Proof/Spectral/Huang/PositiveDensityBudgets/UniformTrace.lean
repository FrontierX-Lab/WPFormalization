import Papers.WP.Proof.Spectral.Huang.AmbientPositiveDensity.TraceCount
import Papers.WP.Proof.Spectral.Funnel.ShiftedFourier.ActualTests
import Papers.WP.Proof.Spectral.Huang.UniformCuspOrbital.Actual

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
namespace WP.V5.Spectral.PositiveBudgets
open WP WP.External WP.V5.Spectral WP.V5.AmbientSpectral
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open CriticalCountProof CriticalMeanProof DetectorProof AmbientPositive CuspUniform
open MeasureTheory Set Filter
open scoped _root_.Topology
variable {P:PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
 {H:HyperbolicCurveGeometry.{u,v,w} G}
 (Top:MulticurveTopology.{u,v,w,z} G H)(MI:MirzakhaniIntegration G H Top)
 (A:AmbientRealization H)(AC:AmbientCurveCompatibility A Top)
 (B:SourceBundle A AC.complete_domain)(W:ClassicalWPSource B)
 (M:HuangBorderedModuliFamily.{u,v,w} G)(D:ClassicalBorderedWPSource W M)
include Top MI A AC B W M D

/-- Genuine uniform base moment on the original positive density box.
ONE constant and genus threshold precede ALL cusp counts. Neither a global
integrability projection nor a desired moment field is supplied. -/
lemma uniform_base_moment (b:HuangBump)(L testBound:ℝ)
 (hTest:∀j:ℕ,1≤j→HuangTest (huangConvolutionTest b j) ((j:ℝ)*L) testBound)
 (a U:ℝ)(ha:0<a)(hU:0≤U):
 ∃C:ℝ,0≤C ∧ ∃N:ℕ,3≤N ∧∀g:ℕ,N≤g→∀n:ℕ,
   a*(g:ℝ)≤(n:ℝ)→(n:ℝ)≤U*(g:ℝ)→
   3≤n ∧ Integrable (fun X:G.Moduli g n (fun _=>0)=>
     huangPrimitiveOrbital H X (huangConvolutionTest b 1) L) (wpProbability G g n) ∧
   (∫X:G.Moduli g n (fun _=>0),|huangPrimitiveOrbital H X (huangConvolutionTest b 1) L|
     ∂wpProbability G g n)≤C*(g:ℝ):=by
 have ht:HuangTest (huangConvolutionTest b 1) L testBound:=by
   simpa only [Nat.cast_one,one_mul] using hTest 1 le_rfl
 obtain ⟨C0,hC0,N0,hN0,hBase⟩:=actual_full_orbital_uniform_first_moment
   Top MI A AC B W D.slices M D.native _ _ _ ht
   (WP.V5.Spectral.ShiftedFourier.actual_convolution_test_smooth_compact b 1 le_rfl).2 a ha
 have hGrowth:Tendsto (fun j:ℕ=>a*(j:ℝ)) atTop atTop:=
   tendsto_natCast_atTop_atTop.const_mul_atTop ha
 obtain ⟨N1,hN1⟩:=(hGrowth.eventually_ge_atTop 3).exists
 refine ⟨C0*U,mul_nonneg hC0.le hU,max N0 N1,hN0.trans (le_max_left _ _),?_⟩
 intro g hg n hna hnu
 have hg0:N0≤g:=(le_max_left _ _).trans hg
 have hg1:N1≤g:=(le_max_right _ _).trans hg
 have hng:(3:ℝ)≤n:=hN1.trans ((mul_le_mul_of_nonneg_left (by exact_mod_cast hg1) ha.le).trans hna)
 have hn:3≤n:=by exact_mod_cast hng
 have hnp:0<(n:ℝ):=by exact_mod_cast (show 0<n by omega)
 have hh:=hBase g hg0 n hna
 have hi:Integrable (fun X:G.Moduli g n (fun _=>0)=>
     huangPrimitiveOrbital H X (huangConvolutionTest b 1) L) (wpProbability G g n):=by
   apply (hh.1.mul_const (n:ℝ)).congr
   exact Eventually.of_forall (fun X=>by dsimp only;field_simp [ne_of_gt hnp])
 have hB:(∫X:G.Moduli g n (fun _=>0),|huangPrimitiveOrbital H X (huangConvolutionTest b 1) L|
     ∂wpProbability G g n)≤C0*(n:ℝ):=by
   have h:=hh.2
   simp_rw [abs_div,abs_of_pos hnp,integral_div] at h
   exact (div_le_iff₀ hnp).mp h
 refine ⟨hn,hi,hB.trans ?_⟩
 nlinarith [mul_le_mul_of_nonneg_left hnu hC0.le]

/-- Paper eq:positive-trace-first-moment, on EVERY fixed compact positive
interval [a,U]. C,N are before ALL g,n,Q and every actual stable proof. -/
theorem uniform_positive_trace_first_moment (b:HuangBump)(L testBound:ℝ)
 (hL:1≤L)(hTestBound:0≤testBound)
 (hTest:∀j:ℕ,1≤j→HuangTest (huangConvolutionTest b j) ((j:ℝ)*L) testBound)
 (a U:ℝ)(ha:0<a)(hU:0≤U):
 ∃C:ℝ,1≤C ∧ ∃N:ℕ,3≤N ∧∀g:ℕ,N≤g→∀n:ℕ,
   a*(g:ℝ)≤(n:ℝ)→(n:ℝ)≤U*(g:ℝ)→∀Q:ℕ,1≤Q→∀hs:WP.Stable g n,
   Integrable (fun X:G.Moduli g n (fun _=>0)=>WP.V5.AmbientSpectral.actualTrace A B W g n hs X b Q 1 L)
     (wpProbability G g n) ∧
   (∫X:G.Moduli g n (fun _=>0),WP.V5.AmbientSpectral.actualTrace A B W g n hs X b Q 1 L
     ∂wpProbability G g n)≤C*(g:ℝ)*(1+(Q:ℝ)):=by
 obtain ⟨M0,hM0,N,hN,hBase⟩:=uniform_base_moment Top MI A AC B W M D b L testBound hTest a U ha hU
 obtain ⟨C,hC,hTrace⟩:=positive_trace_linear_Q G H A B W b L testBound hL hTestBound hTest U M0 hU hM0
 refine ⟨C,hC,N,hN,?_⟩
 intro g hg n hna hnu Q hQ hs
 have hB:=hBase g hg n hna hnu
 have hg3:3≤g:=hN.trans hg
 exact hTrace g n Q hg3 hB.1 hQ hnu hB.2.1 hB.2.2

/- Every compact subset of the actual positive density line lies in one
fixed positive closed interval; the empty compact is retained. -/
omit Top MI A AC B W M D in
lemma compact_positive_bounds (K:Set ℝ)(hK:IsCompact K)(hpos:K⊆Ioi (0:ℝ)):
 ∃a U:ℝ,0<a ∧0≤U ∧∀x∈K,a≤x ∧x≤U:=by
 by_cases hne:K.Nonempty
 · obtain ⟨a,ha,hmin⟩:=hK.exists_isMinOn hne continuousOn_id
   obtain ⟨U,hU,hmax⟩:=hK.exists_isMaxOn hne continuousOn_id
   exact ⟨a,U,hpos ha,(hpos hU).le,fun x hx=>⟨hmin hx,hmax hx⟩⟩
 · refine ⟨1,1,by norm_num,by norm_num,?_⟩
   intro x hx
   exact (hne ⟨x,hx⟩).elim

/-- The paper's literal compact-K uniform first-moment statement, with
C_K,N_K before ALL genus/cusp pairs and ALL polynomial degrees. -/
theorem compact_positive_trace_first_moment (b:HuangBump)(L testBound:ℝ)
 (hL:1≤L)(hTestBound:0≤testBound)
 (hTest:∀j:ℕ,1≤j→HuangTest (huangConvolutionTest b j) ((j:ℝ)*L) testBound)
 (K:Set ℝ)(hK:IsCompact K)(hpos:K⊆Ioi (0:ℝ)):
 ∃C:ℝ,1≤C ∧∃N:ℕ,3≤N ∧∀g:ℕ,N≤g→∀n:ℕ,
   (n:ℝ)/(g:ℝ)∈K→∀Q:ℕ,1≤Q→∀hs:WP.Stable g n,
   Integrable (fun X:G.Moduli g n (fun _=>0)=>WP.V5.AmbientSpectral.actualTrace A B W g n hs X b Q 1 L)
     (wpProbability G g n) ∧
   (∫X:G.Moduli g n (fun _=>0),WP.V5.AmbientSpectral.actualTrace A B W g n hs X b Q 1 L
     ∂wpProbability G g n)≤C*(g:ℝ)*(1+(Q:ℝ)):=by
 obtain ⟨a,U,ha,hU,hbox⟩:=compact_positive_bounds K hK hpos
 obtain ⟨C,hC,N,hN,hTrace⟩:=uniform_positive_trace_first_moment Top MI A AC B W M D
   b L testBound hL hTestBound hTest a U ha hU
 refine ⟨C,hC,N,hN,?_⟩
 intro g hg n hnk Q hQ hs
 have hgp:0<(g:ℝ):=by exact_mod_cast (show 0<g by have hh:=hN.trans hg;omega)
 have hb:=hbox _ hnk
 exact hTrace g hg n ((le_div_iff₀ hgp).mp hb.1) ((div_le_iff₀ hgp).mp hb.2) Q hQ hs
end WP.V5.Spectral.PositiveBudgets
