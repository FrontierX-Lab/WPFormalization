import Papers.WP.Proof.Local.ActualFiniteDensityMean.PointwiseBound
import Papers.WP.Proof.Local.ParabolicMean.Source
import Papers.WP.Proof.Local.RawRootedFibre.SourceLabels

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
open Set MeasureTheory
open scoped Classical UpperHalfPlane MatrixGroups ENNReal BigOperators
namespace WP.V5.FiniteMean
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.WPSource WP.V5.Local.TupleIntegral
open WP.V5.Local.BorderedSource WP.V5.Stage1.CoherentLift WP.V5.Stage1.TrueCutRecording WP.V5.RawFibre
open WP.V5.Local.ParabolicMean
variable {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{0,v} P}
 {H:HyperbolicCurveGeometry.{0,v,w} G}{A:AmbientRealization H}{hc:CompleteAmbient A}
 (SB:SourceBundle A hc)(W0:ClassicalWPSource SB)(S:ClassicalBorderedSlices W0)

/-- Positivity follows internally from the same existing full WP volumes,
including closed stable types. No positive-mass field is added. -/
theorem actual_wp_mass_nonzero (g n:ℕ)(hs:WP.Stable g n):G.wpMeasure g n (fun _=>0) univ≠0:=by
 let _ := source_wp_probability (G:=G) g n hs
 intro hz
 have h0:wpProbability G g n univ=0:=by simp only [wpProbability,Measure.smul_apply,smul_eq_mul,hz,mul_zero]
 have h1:wpProbability G g n univ=1:=measure_univ
 exact zero_ne_one (h0.symm.trans h1)

include W0 S in
theorem actual_sourceSigned_probability_integrable (T:MulticurveTopology.{0,v,w,z} G H)
 (g n:ℕ)(hg:3≤g)(hs:WP.Stable g n)(R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)
 (f:WindowTuple R j→ℝ)(hf:Measurable f)(C:ℝ)(hC:0≤C)(hb:∀t,|f t|≤C):
 Integrable (fun X:G.Moduli g n (fun _=>0)=>WP.V5.OuterSigned.sourceSigned
  (A.model g n X) (hc g n X) (SB.regularity g n hs X) R j (extendWindowTest f)) (wpProbability G g n):=by
 let beta:=sourceCuspEquiv W0 g n hs
 have hLabels:SourceLabelsAgree A hc beta W0 hs:=sourceCuspEquiv_labels W0 g n hs
 have h11:(g,n)≠(1,1):=by intro h;have:=congrArg Prod.fst h;omega
 have h20:(g,n)≠(2,0):=by intro h;have:=congrArg Prod.fst h;omega
 have hi:=WP.V5.OuterSigned.integrable_sourceSigned (SB:=SB) A hc hs T W0 S beta hLabels
  h11 h20 R hR j hj f hf C hC hb
 exact hi.smul_measure (ENNReal.inv_ne_top.mpr (actual_wp_mass_nonzero g n hs))

include SB in
/-- The actual physical area identity is supplied by the original source,
not inserted as a new normalization. -/
theorem actual_ambient_area (g n:ℕ)(hs:WP.Stable g n)(X:G.Moduli g n (fun _=>0)):
 ((A.model g n X).surface.area univ).toReal=physicalArea g n:=by
 rw [←SB.area_eq_source g n hs X,SB.actualArea g n hs X]
 exact ENNReal.toReal_ofReal (physicalArea_pos g n hs).le

/-- One cap before every valid source type and every test. This produces a
true source-norm bound for later scalar normalization, without an asymptotic
or own result premise. -/
theorem actual_nonannular_expectation_bound (R:ℝ)(hR:0≤R):
 ∃M:ℕ,∀(g n:ℕ)(hs:WP.Stable g n)(j:ℕ)(f:WindowTuple R j→ℝ),Measurable f→
 (∀t,|f t|≤1)→
 |∫X:G.Moduli g n (fun _=>0),WP.V5.OuterSigned.sourceSigned
   (A.model g n X) (hc g n X) (SB.regularity g n hs X) R j (extendWindowTest f)
   ∂wpProbability G g n|≤(M:ℝ)^j*physicalArea g n:=by
 obtain ⟨M,hM⟩:=sourceSigned_uniform_unit_bound.{0,w} R hR
 refine ⟨M,?_⟩
 intro g n hs j f hf hb
 let _ := source_wp_probability (G:=G) g n hs
 have hBound:∀ᵐX:G.Moduli g n (fun _=>0) ∂wpProbability G g n,
  ‖WP.V5.OuterSigned.sourceSigned (A.model g n X) (hc g n X) (SB.regularity g n hs X) R j (extendWindowTest f)‖≤
   (M:ℝ)^j*physicalArea g n:=by
   apply Filter.Eventually.of_forall
   intro X
   simpa only [Real.norm_eq_abs,actual_ambient_area SB g n hs X] using
    hM (A.model g n X) (hc g n X) (SB.regularity g n hs X)
     (chosenSourceLift (A.model g n X).surface) j f hf hb
 simpa only [Real.norm_eq_abs,Measure.real,measure_univ,ENNReal.toReal_one,mul_one] using
  norm_integral_le_of_norm_le_const hBound

end WP.V5.FiniteMean
