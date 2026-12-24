import Papers.WP.Proof.Geometry.PositiveSimpleFirstMoment.Uniform.Planar

/-! Genuine all-test bounds on both nonleading simple-curve subclasses.
The constants precede the original cusp count and every Borel weight. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
universe u v w z
open scoped Classical BigOperators ENNReal Topology
namespace WP.V5.SimpleUniform
open Set Filter MeasureTheory WP.External WP.RandomGeometry
open WP.V5.Stage1.SimpleFirstMean WP.V5.Stage1.PositivePlanar.Weighted
variable {P:PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
 (H:HyperbolicCurveGeometry.{u,v,w} G)(T:MulticurveTopology.{u,v,w,z} G H)
 (MI:MirzakhaniIntegration G H T)

include T MI in
theorem all_simple_minus_planar_uniform (L:ℝ)(hL:0≤L):
 ∃K:ℝ,0≤K ∧∃N:ℕ,∀g:ℕ,N≤g→∀n:ℕ,∀f:ℝ→ℝ,Measurable f→
   (∀t∈Icc (0:ℝ) L,|f t|≤1)→
   |(∫X:G.Moduli g n (fun _=>0),simpleSum H X L f ∂wpProbability G g n)/(g:ℝ)-
     (∫X:G.Moduli g n (fun _=>0),planarSum H X L f ∂wpProbability G g n)/(g:ℝ)|≤K/(g:ℝ):=by
 obtain ⟨Nn,hNn⟩:=WP.V5.Stage1.NonseparatingMean.weighted_mean_uniform_upper T MI
 obtain ⟨K,hK,Np,hNp⟩:=WP.V5.Stage1.PositiveSeparatingMean.weighted_mean_uniform_inverse_genus T MI
 obtain ⟨Ns,hNs⟩:=simpleSum_integrable_and_mean H T MI
 let A:=Real.exp L*L^2
 let B:=Real.exp L*(L^2/2)*K
 have hA:0≤A:=by dsimp [A];positivity
 have hB:0≤B:=by dsimp [B];positivity
 refine ⟨A+B,add_nonneg hA hB,max 2 (max Ns (max Nn Np)),?_⟩
 intro g hg n f hf hb
 have hg2:2≤g:=(le_max_left _ _).trans hg
 have hs:Ns≤g:=(le_max_left _ _).trans ((le_max_right _ _).trans hg)
 have hn:Nn≤g:=(le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hg))
 have hp:Np≤g:=(le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hg))
 have hgn:1≤(g:ℝ):=by exact_mod_cast (show 1≤g by omega)
 have hg0:0≤(g:ℝ):=Nat.cast_nonneg _
 have hnon:|(∫X:G.Moduli g n (fun _=>0),WP.V5.Stage1.NonseparatingMean.curveSum T X L f
     ∂wpProbability G g n)|≤A:=by
   exact abs_integral_le_integral_abs.trans (by
     simpa only [one_mul] using (hNn g hn n L hL f hf 1 hb).2)
 have hsep:|(∫X:G.Moduli g n (fun _=>0),WP.V5.Stage1.PositiveSeparatingMean.curveSum T X L f
     ∂wpProbability G g n)|≤B/(g:ℝ):=by
   exact abs_integral_le_integral_abs.trans (by
     simpa only [one_mul] using (hNp g hp n L hL f hf 1 hb).2)
 rw [(hNs g hs n L hL f hf 1 hb).2]
 have he:∀a b c:ℝ,(a+b+c)/(g:ℝ)-a/(g:ℝ)=(b+c)/(g:ℝ):=by intros;ring
 rw [he,abs_div,abs_of_nonneg hg0]
 apply div_le_div_of_nonneg_right _ hg0
 exact (abs_add_le _ _).trans ((add_le_add hnon hsep).trans
   (add_le_add le_rfl (div_le_self hB hgn)))

end WP.V5.SimpleUniform
