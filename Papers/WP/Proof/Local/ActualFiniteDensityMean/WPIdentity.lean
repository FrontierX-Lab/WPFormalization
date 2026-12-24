import Papers.WP.Proof.Local.ActualFiniteDensityMean.Parts
import Papers.WP.Proof.Local.ActualFiniteDensityMean.Components
import Papers.WP.Proof.Local.TupleIntegral.PrelimitSource

/-! Literal W5/W6/W7 handoff: the same original factorial measure is
identified with the three actual signed WP means and physical area. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe v w z
open Set MeasureTheory
open scoped Classical UpperHalfPlane MatrixGroups ENNReal BigOperators
namespace WP.V5.FiniteMean
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.TupleIntegral WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.RawFibre WP.V5.AnnularMean WP.V5.Local.ParabolicMean WP.V5.Stage1.CoherentLift
open WP.V5.Local.Factorial WP.V5.Local.Factorial.InversionProof
variable {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{0,v} P}
 {H:HyperbolicCurveGeometry.{0,v,w} G}{A:AmbientRealization H}{hc:CompleteAmbient A}
 (SB:SourceBundle A hc)(W0:ClassicalWPSource SB)(S:ClassicalBorderedSlices W0)
 (T:MulticurveTopology.{0,v,w,z} G H)(MI:MirzakhaniIntegration G H T)

include W0 S T MI in
/-- Same original alpha prelimit, actual area and genuine signed integrals.
One genus threshold precedes ALL n/radii/positive orders/unit-bounded Borel
window tests. Sampling and positive WP mass are supplied internally. -/
theorem source_prelimit_three_term:
 ∃N:ℕ,∀g≥N,∀n:ℕ,∀hs:WP.Stable g n,∀(R:ℝ)(_hR:0≤R)(j:ℕ)(_hj:0<j),
 ∀f:WindowTuple R j→ℝ,Measurable f→(∀t,|f t|≤1)→
 prelimitWindowIntegral SB g n hs R j f=
 cuspCoefficient g n*WP.V5.Stage1.AnnularBound.parabolicWindowFibre R j f+
 (∫X:G.Moduli g n (fun _=>0),actualSimpleSum (A.model g n X) R (annularWeight R j f) ∂wpProbability G g n)/physicalArea g n+
 (∫X:G.Moduli g n (fun _=>0),WP.V5.OuterSigned.sourceSigned (A.model g n X) (hc g n X)
  (SB.regularity g n hs X) R j (extendWindowTest f) ∂wpProbability G g n)/physicalArea g n:=by
 obtain ⟨Ns,hNs⟩:=actual_simple_signed_mean A hc T MI W0 S
 refine ⟨max Ns 3,?_⟩
 intro g hg n hs R hR j hj f hf hb
 have hgs:Ns≤g:=(le_max_left Ns 3).trans hg
 have hg3:3≤g:=(le_max_right Ns 3).trans hg
 let _ := source_wp_probability (G:=G) g n hs
 obtain ⟨K,hK,hWeights⟩:=all_order_uniform_annular_weights R
 obtain ⟨hw,_hp,hB⟩:=hWeights j hj f hf hb
 have hIntS:Integrable (fun X:G.Moduli g n (fun _=>0)=>actualSimpleSum (A.model g n X) R (annularWeight R j f)) (wpProbability G g n):=
  (hNs g hgs n R hR (annularWeight R j f) hw K (fun t _=>hB t)).1
 have hIntN:=actual_sourceSigned_probability_integrable SB W0 S T g n hg3 hs R hR j hj f hf 1 zero_le_one hb
 have hIntP:Integrable (fun _:G.Moduli g n (fun _=>0)=>(n:ℝ)*WP.V5.Stage1.AnnularBound.parabolicWindowFibre R j f) (wpProbability G g n):=integrable_const _
 have hPoint(X:G.Moduli g n (fun _=>0)):
  (∫fr:FrameBundle (SB.group g n hs X),∑t:OrderedTuple (frameConfiguration (SB.group g n hs X) R fr).atoms j,
    f (orderedTupleInWindow (SB.group g n hs X) R fr j t) ∂frameMeasure (SB.group g n hs X))=
   (n:ℝ)*WP.V5.Stage1.AnnularBound.parabolicWindowFibre R j f+
   actualSimpleSum (A.model g n X) R (annularWeight R j f)+
   WP.V5.OuterSigned.sourceSigned (A.model g n X) (hc g n X) (SB.regularity g n hs X) R j (extendWindowTest f):=by
    have h:=actual_three_term_frame_identity (A.model g n X) (hc g n X) (SB.regularity g n hs X)
     (chosenSourceLift (A.model g n X).surface) ((W0.typeData g n hs).sourceCusps X).peripheral R hR j hj f hf 1 hb
    simpa only [source_annular_sum_eq _ R j hj f] using h
 have he:(fun X:G.Moduli g n (fun _=>0)=>
   ∫fr:FrameBundle (SB.group g n hs X),∑t:OrderedTuple (frameConfiguration (SB.group g n hs X) R fr).atoms j,
    f (orderedTupleInWindow (SB.group g n hs X) R fr j t) ∂frameMeasure (SB.group g n hs X))=
  (fun X=>(n:ℝ)*WP.V5.Stage1.AnnularBound.parabolicWindowFibre R j f+
   actualSimpleSum (A.model g n X) R (annularWeight R j f)+
   WP.V5.OuterSigned.sourceSigned (A.model g n X) (hc g n X) (SB.regularity g n hs X) R j (extendWindowTest f)):=funext hPoint
 have hsum:=integral_add (hIntP.add hIntS) hIntN
 have hps:=integral_add hIntP hIntS
 simp only [Pi.add_apply] at hsum hps
 rw [source_prelimit_window_identity SB W0 g n hs R hR (actual_wp_mass_nonzero g n hs) j f hf
   ⟨1,fun t=>by simpa only [Real.norm_eq_abs] using hb t⟩,
  he,hsum,hps,integral_const]
 simp only [Measure.real,measure_univ,ENNReal.toReal_one,one_smul]
 unfold cuspCoefficient physicalArea
 simp only [div_eq_mul_inv]
 ring

end WP.V5.FiniteMean
