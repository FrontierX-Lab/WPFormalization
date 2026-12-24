import Papers.WP.Proof.Geometry.PositiveSimpleFirstMoment.Uniform.Assembly

/-! Fixed norm-bound scaling for the complete actual simple first mean.
The bound is chosen before all Borel tests; no smoothness is requested. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
universe u v w z
open scoped Classical BigOperators ENNReal Topology
namespace WP.V5.SimpleUniform
open Set Filter MeasureTheory WP.External WP.RandomGeometry
open WP.V5.Stage1.SimpleFirstMean WP.V5.Stage1.PositivePlanar
variable {P:PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
 (H:HyperbolicCurveGeometry.{u,v,w} G)(T:MulticurveTopology.{u,v,w,z} G H)
 (MI:MirzakhaniIntegration G H T)

include T MI in
theorem all_simple_first_mean_uniform_bound
 (gs ns:ℕ→ℕ)(hg:Tendsto gs atTop atTop)(lam:ℝ)(hlam:0<lam)
 (hd:Tendsto (fun m=>(ns m:ℝ)/(gs m:ℝ)) atTop (𝓝 lam))
 (L:ℝ)(hL:0≤L)(C:ℝ)(hC:0<C):
 ∀ε:ℝ,0<ε→∃N:ℕ,∀m≥N,∀f:ℝ→ℝ,Measurable f→
   (∀t∈Icc (0:ℝ) L,|f t|≤C)→
   |(∫X:G.Moduli (gs m) (ns m) (fun _=>0),simpleSum H X L f
       ∂wpProbability G (gs m) (ns m))/(gs m:ℝ)-
     (∫t in Icc 0 L,f t*t*positivePlanarDensity P G lam t)|≤ε:=by
 intro ε hε
 obtain ⟨N,hN⟩:=all_simple_first_mean_uniform H T MI gs ns hg lam hlam hd L hL (ε/C) (div_pos hε hC)
 refine ⟨N,?_⟩
 intro m hm f hf hb
 let q:=fun t=>f t/C
 have hq:Measurable q:=hf.div_const C
 have hqb:∀t∈Icc (0:ℝ) L,|q t|≤1:=by
   intro t ht
   rw [abs_div,abs_of_pos hC]
   exact (div_le_one hC).mpr (hb t ht)
 have hbound:=hN m hm q hq hqb
 have hs:(fun X:G.Moduli (gs m) (ns m) (fun _=>0)=>simpleSum H X L q)=
     (fun X=>simpleSum H X L f/C):=by
   funext X
   exact (Finset.sum_div (shortSimpleFamily H X L) (fun gamma=>f (H.length gamma)) C).symm
 have hi:(∫t in Icc 0 L,q t*t*positivePlanarDensity P G lam t)=
     (∫t in Icc 0 L,f t*t*positivePlanarDensity P G lam t)/C:=by
   rw [←integral_div]
   apply integral_congr_ae
   exact Eventually.of_forall (fun t=>by dsimp [q];ring)
 rw [hs,integral_div,hi] at hbound
 have he:∀a b:ℝ,(a/C)/(gs m:ℝ)-b/C=(a/(gs m:ℝ)-b)/C:=by intros;ring
 rw [he,abs_div,abs_of_pos hC] at hbound
 have hh:|((∫X:G.Moduli (gs m) (ns m) (fun _=>0),simpleSum H X L f
       ∂wpProbability G (gs m) (ns m))/(gs m:ℝ)-
     (∫t in Icc 0 L,f t*t*positivePlanarDensity P G lam t))|≤(ε/C)*C:=
   (div_le_iff₀ hC).mp hbound
 simpa only [div_mul_cancel₀ ε hC.ne'] using hh

end WP.V5.SimpleUniform
