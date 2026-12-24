import Papers.WP.Proof.Geometry.PositiveSimpleFirstMoment.Uniform.Nonleading

/-! Complete actual simple-curve first mean uniformly in all bounded Borel
weights. Each component uses the original catalog and SAME WP probability. -/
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
/-- One threshold before every physical bounded Borel weight, with the
complete original unoriented simple catalog. No desired mean is a field. -/
theorem all_simple_first_mean_uniform
 (gs ns:ℕ→ℕ)(hg:Tendsto gs atTop atTop)(lam:ℝ)(hlam:0<lam)
 (hd:Tendsto (fun m=>(ns m:ℝ)/(gs m:ℝ)) atTop (𝓝 lam))
 (L:ℝ)(hL:0≤L):
 ∀ε:ℝ,0<ε→∃N:ℕ,∀m≥N,∀f:ℝ→ℝ,Measurable f→
   (∀t∈Icc (0:ℝ) L,|f t|≤1)→
   |(∫X:G.Moduli (gs m) (ns m) (fun _=>0),simpleSum H X L f
       ∂wpProbability G (gs m) (ns m))/(gs m:ℝ)-
     (∫t in Icc 0 L,f t*t*positivePlanarDensity P G lam t)|≤ε:=by
 obtain ⟨K,_hK,N0,hN0⟩:=all_simple_minus_planar_uniform H T MI L hL
 have ht:Tendsto (fun m=>K/(gs m:ℝ)) atTop (𝓝 0):=
   (tendsto_const_div_atTop_nhds_zero_nat K).comp hg
 intro ε hε
 obtain ⟨Np,hNp⟩:=planar_first_mean_uniform H T MI gs ns hg lam hlam hd L hL (ε/2) (by positivity)
 have hev:∀ᶠm in atTop,N0≤gs m ∧K/(gs m:ℝ)<ε/2:=by
   exact (hg.eventually_ge_atTop N0).and (ht.eventually (gt_mem_nhds (by positivity)))
 obtain ⟨Ne,hNe⟩:=eventually_atTop.mp hev
 refine ⟨max Np Ne,?_⟩
 intro m hm f hf hb
 have hmp:Np ≤ m:=(le_max_left _ _).trans hm
 have hme:Ne ≤ m:=(le_max_right _ _).trans hm
 calc
  _≤|(∫X:G.Moduli (gs m) (ns m) (fun _=>0),simpleSum H X L f
       ∂wpProbability G (gs m) (ns m))/(gs m:ℝ)-
       (∫X:G.Moduli (gs m) (ns m) (fun _=>0),WP.V5.Stage1.PositivePlanar.Weighted.planarSum H X L f
         ∂wpProbability G (gs m) (ns m))/(gs m:ℝ)|+
      |(∫X:G.Moduli (gs m) (ns m) (fun _=>0),WP.V5.Stage1.PositivePlanar.Weighted.planarSum H X L f
         ∂wpProbability G (gs m) (ns m))/(gs m:ℝ)-
       (∫t in Icc 0 L,f t*t*positivePlanarDensity P G lam t)|:=abs_sub_le _ _ _
  _≤K/(gs m:ℝ)+ε/2:=add_le_add (hN0 (gs m) (hNe m hme).1 (ns m) f hf hb) (hNp m hmp f hf hb)
  _≤ε:=by linarith [(hNe m hme).2]

end WP.V5.SimpleUniform
