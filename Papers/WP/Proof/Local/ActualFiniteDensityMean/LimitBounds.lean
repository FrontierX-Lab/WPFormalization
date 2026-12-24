import Papers.WP.Proof.Local.ActualFiniteDensityMean.Rescale
import Papers.WP.Proof.Local.ActualAnnularSimpleMean.Simple

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe v w
open Set Filter MeasureTheory
open scoped Classical UpperHalfPlane MatrixGroups ENNReal BigOperators Topology
namespace WP.V5.FiniteMean
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.TupleIntegral WP.V5.Local.WPSource
open WP.V5.RawFibre WP.V5.AnnularMean WP.V5.Local.ParabolicMean WP.V5.Stage1.LeadingLimit WP.V5.Stage1.PositivePlanar
variable {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{0,v} P}
 {H:HyperbolicCurveGeometry.{0,v,w} G}{A:AmbientRealization H}{hc:CompleteAmbient A}

/-- This elementary consumer derives a norm bound from the actual source
cap and its already proved uniform component convergence. In the final
mean theorem hMean is supplied by a03c8525, never assumed as a source field. -/
theorem nonannular_limit_unit_bound (SB:SourceBundle A hc)
 (gs ns:ℕ→ℕ)(hs:∀m,WP.Stable (gs m) (ns m))
 (hg:Tendsto gs atTop atTop)(lam:ℝ)(hlam:0<lam)
 (hd:Tendsto (fun m=>(ns m:ℝ)/(gs m:ℝ)) atTop (𝓝 lam))
 (R:ℝ)(hR:0≤R)(j:ℕ)(L:BorelWindowTest R j→ℝ)
 (hMean:∀eps:ℝ,0<eps→∃N:ℕ,∀m≥N,∀f:BorelWindowTest R j,(∀t,|f.val t|≤1)→
 |(∫X:G.Moduli (gs m) (ns m) (fun _=>0),WP.V5.OuterSigned.sourceSigned
   (A.model (gs m) (ns m) X) (hc (gs m) (ns m) X) (SB.regularity (gs m) (ns m) (hs m) X)
   R j (extendWindowTest f.val) ∂wpProbability G (gs m) (ns m))/(ns m:ℝ)-L f|≤eps):
 ∃C:ℝ,0≤C ∧∀f:BorelWindowTest R j,(∀t,|f.val t|≤1)→|L f|≤C:=by
 obtain ⟨M,hM⟩:=actual_nonannular_expectation_bound SB R hR
 obtain ⟨N,hN⟩:=hMean 1 zero_lt_one
 have hn:=cusps_tendsto_of_positive_density gs ns hg lam hlam hd
 obtain ⟨Nn,hNn⟩:=eventually_atTop.mp (hn.eventually_ge_atTop 1)
 let m:=max N Nn
 have hnm:1≤ns m:=hNn m (le_max_right N Nn)
 have hp:(0:ℝ)<ns m:=by exact_mod_cast (show 0<ns m by omega)
 let B:ℝ:=(M:ℝ)^j*physicalArea (gs m) (ns m)/(ns m:ℝ)
 refine ⟨abs B+1,by positivity,?_⟩
 intro f hf
 have hclose:=hN m (le_max_left N Nn) f hf
 have hb:=hM (gs m) (ns m) (hs m) j f.val f.property.1 hf
 have hb':abs ((∫X:G.Moduli (gs m) (ns m) (fun _=>0),WP.V5.OuterSigned.sourceSigned
   (A.model (gs m) (ns m) X) (hc (gs m) (ns m) X) (SB.regularity (gs m) (ns m) (hs m) X)
   R j (extendWindowTest f.val) ∂wpProbability G (gs m) (ns m))/(ns m:ℝ))≤B:=by
    rw [abs_div,abs_of_pos hp]
    exact div_le_div_of_nonneg_right hb hp.le
 have habs:=abs_sub_le (L f) ((∫X:G.Moduli (gs m) (ns m) (fun _=>0),WP.V5.OuterSigned.sourceSigned
   (A.model (gs m) (ns m) X) (hc (gs m) (ns m) X) (SB.regularity (gs m) (ns m) (hs m) X)
   R j (extendWindowTest f.val) ∂wpProbability G (gs m) (ns m))/(ns m:ℝ)) 0
 simp only [sub_zero] at habs
 rw [abs_sub_comm] at hclose
 exact habs.trans (by nlinarith [le_abs_self B])

/-- Uniform integrability and norm control of the explicit actual annular
limit over ALL original unit-bounded Borel window tests. -/
theorem simple_limit_unit_bound
 (gs ns:ℕ→ℕ)(hg:Tendsto gs atTop atTop)(lam:ℝ)(hlam:0<lam)
 (hd:Tendsto (fun m=>(ns m:ℝ)/(gs m:ℝ)) atTop (𝓝 lam))
 (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j):
 ∃C:ℝ,0≤C ∧∀f:WindowTuple R j→ℝ,Measurable f→(∀t,|f t|≤1)→
 IntegrableOn (fun t=>annularWeight R j f t*t*positivePlanarDensity P G lam t) (Icc 0 R) ∧
 |∫t in Icc 0 R,annularWeight R j f t*t*positivePlanarDensity P G lam t|≤C:=by
 have hu:=planar_jacobian_uniform P G gs ns hg lam hlam hd R hR
 have hcont:=hu.continuousOn (Filter.Frequently.of_forall (fun m=>(planar_jacobian_continuous P (gs m) (ns m)).continuousOn))
 obtain ⟨B,hB⟩:=isCompact_Icc.bddAbove_image hcont.norm
 let D:ℝ:=max B 0
 have hD:0≤D:=le_max_right _ _
 obtain ⟨K,hK,hWeights⟩:=all_order_uniform_annular_weights R
 let mu:Measure ℝ:=volume.restrict (Icc 0 R)
 refine ⟨K*D*mu.real univ,by dsimp [mu];positivity,?_⟩
 intro f hf hb
 obtain ⟨hw,_hp,hW⟩:=hWeights j hj f hf hb
 have hInt:IntegrableOn (fun t=>t*positivePlanarDensity P G lam t) (Icc 0 R):=
  hcont.integrableOn_Icc
 have hm:AEStronglyMeasurable (fun t=>annularWeight R j f t*(t*positivePlanarDensity P G lam t)) mu:=
  hw.aestronglyMeasurable.mul hInt.aestronglyMeasurable
 have hBound:∀ᵐt∂mu,‖annularWeight R j f t*(t*positivePlanarDensity P G lam t)‖≤K*D:=by
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [norm_mul,Real.norm_eq_abs]
  exact mul_le_mul (hW t) ((hB ⟨t,ht,rfl⟩).trans (le_max_left B 0)) (norm_nonneg _) hK.le
 refine ⟨?_,?_⟩
 · change Integrable (fun t=>annularWeight R j f t*t*positivePlanarDensity P G lam t) mu
   simpa only [mul_assoc] using Integrable.of_bound hm (K*D) hBound
 · simpa only [mul_assoc,Real.norm_eq_abs] using norm_integral_le_of_norm_le_const hBound

end WP.V5.FiniteMean
