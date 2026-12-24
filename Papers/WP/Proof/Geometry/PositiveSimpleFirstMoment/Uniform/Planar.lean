import Papers.WP.Proof.Geometry.PositiveSimpleFirstMoment.Assembly

/-! Actual complete planar first mean uniformly over all bounded Borel
physical tests. The full numerical density convergence is proved upstream. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
open scoped Classical BigOperators ENNReal Topology
namespace WP.V5.SimpleUniform
open Set Filter MeasureTheory WP.External WP.RandomGeometry
open WP.V5.Stage1.PositivePlanar WP.V5.Stage1.PositivePlanar.Weighted
variable {P:PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
 (H:HyperbolicCurveGeometry.{u,v,w} G)(T:MulticurveTopology.{u,v,w,z} G H)
 (MI:MirzakhaniIntegration G H T)

include T MI in
/-- The threshold precedes every bounded Borel test of norm at most one.
Every original planar-cap cusp count remains in the exact density. -/
theorem planar_first_mean_uniform
 (gs ns:ℕ→ℕ)(hg:Tendsto gs atTop atTop)(lam:ℝ)(hlam:0<lam)
 (hd:Tendsto (fun m=>(ns m:ℝ)/(gs m:ℝ)) atTop (𝓝 lam))
 (L:ℝ)(hL:0≤L):
 ∀ε:ℝ,0<ε→∃N:ℕ,∀m≥N,∀f:ℝ→ℝ,Measurable f→
   (∀t∈Icc (0:ℝ) L,|f t|≤1)→
   |(∫X:G.Moduli (gs m) (ns m) (fun _=>0),planarSum H X L f
       ∂wpProbability G (gs m) (ns m))/(gs m:ℝ)-
     (∫t in Icc 0 L,f t*t*positivePlanarDensity P G lam t)|≤ε:=by
 have hu:=planar_jacobian_uniform P G gs ns hg lam hlam hd L hL
 have ht:ContinuousOn (fun t=>t*positivePlanarDensity P G lam t) (Icc 0 L):=
   hu.continuousOn (Frequently.of_forall (fun m=>(planar_jacobian_continuous P (gs m) (ns m)).continuousOn))
 let μ:Measure ℝ:=volume.restrict (Icc 0 L)
 let _ :IsFiniteMeasure μ:=⟨by
   rw [Measure.restrict_apply_univ]
   exact isCompact_Icc.measure_lt_top⟩
 have hμ:μ.real Set.univ=L:=by
   simp only [μ,measureReal_def,Measure.restrict_apply_univ,Real.volume_Icc,sub_zero,
     ENNReal.toReal_ofReal hL]
 intro ε hε
 let δ:=ε/(L+1)
 have hδ:0<δ:=div_pos hε (by linarith)
 have hev:∀ᶠm in atTop,(2≤gs m) ∧∀t∈Icc 0 L,
     |t*planarCutDensity P (gs m) (ns m) t/(gs m:ℝ)-t*positivePlanarDensity P G lam t|<δ:=by
   filter_upwards [hg.eventually_ge_atTop 2,Metric.tendstoUniformlyOn_iff.mp hu δ hδ] with m hm hh
   refine ⟨hm,?_⟩
   intro t hmem
   simpa only [Real.dist_eq,abs_sub_comm] using hh t hmem
 obtain ⟨N,hN⟩:=eventually_atTop.mp hev
 refine ⟨N,?_⟩
 intro m hm f hf hbound
 have hg2:2≤gs m:=(hN m hm).1
 let Jm:=fun t=>t*planarCutDensity P (gs m) (ns m) t/(gs m:ℝ)
 let J:=fun t=>t*positivePlanarDensity P G lam t
 have hfb:∀ᵐt∂μ,‖f t‖≤1:=by
   filter_upwards [ae_restrict_mem measurableSet_Icc] with t hmem
   simpa only [Real.norm_eq_abs] using hbound t hmem
 have hIm:Integrable (fun t=>f t*Jm t) μ:=
   ((planar_jacobian_continuous P (gs m) (ns m)).continuousOn.integrableOn_Icc).bdd_mul
     hf.aestronglyMeasurable hfb
 have hIt:Integrable (fun t=>f t*J t) μ:=
   ht.integrableOn_Icc.bdd_mul hf.aestronglyMeasurable hfb
 have he:(∫X:G.Moduli (gs m) (ns m) (fun _=>0),planarSum H X L f
       ∂wpProbability G (gs m) (ns m))/(gs m:ℝ)-
     (∫t in Icc 0 L,f t*t*positivePlanarDensity P G lam t)=
       ∫t,f t*(Jm t-J t) ∂μ:=by
   rw [planarSum_signed_mean H T MI hg2 L f hf 1 hbound,←integral_div]
   have h1:(fun t=>f t*t*planarCutDensity P (gs m) (ns m) t/(gs m:ℝ))=
       (fun t=>f t*Jm t):=by funext t;dsimp [Jm];ring
   have h2:(fun t=>f t*t*positivePlanarDensity P G lam t)=(fun t=>f t*J t):=by
     funext t;dsimp [J];ring
   rw [h1,h2,←integral_sub hIm hIt]
   apply integral_congr_ae
   exact Eventually.of_forall (fun t=>by ring)
 have hb:∀ᵐt∂μ,‖f t*(Jm t-J t)‖≤δ:=by
   filter_upwards [ae_restrict_mem measurableSet_Icc] with t hmem
   rw [Real.norm_eq_abs,abs_mul]
   have herr:|Jm t-J t|≤δ:=((hN m hm).2 t hmem).le
   exact (mul_le_mul (hbound t hmem) herr (abs_nonneg _) zero_le_one).trans_eq (one_mul δ)
 rw [he]
 calc
  _≤δ*μ.real Set.univ:=by simpa only [Real.norm_eq_abs] using norm_integral_le_of_norm_le_const hb
  _=ε*L/(L+1):=by rw [hμ];dsimp [δ];ring
  _≤ε:=(div_le_iff₀ (by linarith:0<L+1)).mpr (by nlinarith)

end WP.V5.SimpleUniform
