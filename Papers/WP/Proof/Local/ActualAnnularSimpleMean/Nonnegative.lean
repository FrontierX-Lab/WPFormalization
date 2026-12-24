import Papers.WP.Proof.Local.ActualAnnularSimpleMean.OldCatalogue
import Papers.WP.Proof.Local.RawRootedFibre.SourceLabels

/-! The actual source simple-curve length intensity equals the numerical
catalogue intensity, using genuine marked cutting internally. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
open Set MeasureTheory
open scoped Classical UpperHalfPlane MatrixGroups ENNReal BigOperators
namespace WP.V5.AnnularMean
open WP.External WP.External.HyperbolicPacking WP.Critical
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Stage1.TrueCutRecording WP.V5.Stage1.TrueCutExpectation WP.V5.Stage1.SimpleFirstMean
variable {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
 {H:HyperbolicCurveGeometry.{u,v,w} G}(A:AmbientRealization H)(hcA:CompleteAmbient A)
 (T:MulticurveTopology.{u,v,w,z} G H)(MI:MirzakhaniIntegration G H T)
 {SB:SourceBundle A hcA}(W0:ClassicalWPSource SB)(Slices:ClassicalBorderedSlices W0)
 {g n:ℕ}

include W0 Slices MI in
/-- Actual geometry, SAME physical length and SAME WP measure. The existing
source-cusp catalogue is used only inside the proof, before any integration. -/
theorem actual_simple_nn_integral (hg:WP.Stable g n)
 (h11:(g,n)≠(1,1))(h20:(g,n)≠(2,0))(W:ℝ)(f:ℝ→ℝ≥0∞)(hf:Measurable f):
 Measurable (fun X:G.Moduli g n (fun _=>0)=>actualSimpleSum (A.model g n X) W f) ∧
 (∫⁻X,actualSimpleSum (A.model g n X) W f ∂G.wpMeasure g n (fun _=>0))=
 (∫⁻X,simpleSum H X W f ∂G.wpMeasure g n (fun _=>0)):=by
 let beta:=WP.V5.RawFibre.sourceCuspEquiv W0 g n hg
 have hLabels:SourceLabelsAgree A hcA beta W0 hg:=
  WP.V5.RawFibre.sourceCuspEquiv_labels W0 g n hg
 have hF:Measurable (fun x:Fin 1→ℝ=>f (x 0)):=hf.comp (measurable_pi_apply 0)
 have h (o:T.Orbit g n 1):=
  actual_shape_length_weighted_integral A hcA T MI W0 Slices beta hg hLabels h11 h20 o W
   (fun x=>f (x 0)) hF
 have he (X:G.Moduli g n (fun _=>0)):=actual_simple_catalogue_partition A hcA T beta W f X
 constructor
 · have hm:=Finset.measurable_sum (Finset.univ:Finset (T.Orbit g n 1)) (fun o _=>(h o).1)
   have he' : (fun X:G.Moduli g n (fun _=>0)=>∑o:T.Orbit g n 1,trueShapeLengthSum A hcA beta (T.cut o) W (fun x=>f (x 0)) X)=
    (fun X=>actualSimpleSum (A.model g n X) W f):=funext he
   rwa [he'] at hm
 · calc
    _ = ∫⁻X,∑o:T.Orbit g n 1,trueShapeLengthSum A hcA beta (T.cut o) W (fun x=>f (x 0)) X ∂G.wpMeasure g n (fun _=>0):=by
     apply lintegral_congr;intro X;exact (he X).symm
    _ = ∑o:T.Orbit g n 1,∫⁻X,trueShapeLengthSum A hcA beta (T.cut o) W (fun x=>f (x 0)) X ∂G.wpMeasure g n (fun _=>0):=
     lintegral_finsetSum _ (fun o _=>(h o).1)
    _ = ∑o:T.Orbit g n 1,∫⁻X,T.orbitSum o (fun x=>cutLengthTest 1 W x*f (x 0)) X ∂G.wpMeasure g n (fun _=>0):=
     Finset.sum_congr rfl (fun o _=>(h o).2)
    _ = ∫⁻X,∑o:T.Orbit g n 1,T.orbitSum o (fun x=>cutLengthTest 1 W x*f (x 0)) X ∂G.wpMeasure g n (fun _=>0):=
     (lintegral_finsetSum _ (fun o _=>MI.orbitSum_measurable o _ ((cutLengthTest_measurable 1 W).mul hF))).symm
    _ = _:=by apply lintegral_congr;intro X;exact old_simple_catalogue T X W f

include W0 Slices MI in
theorem actual_simple_nn_probability_integral (hg:WP.Stable g n)
 (h11:(g,n)≠(1,1))(h20:(g,n)≠(2,0))(W:ℝ)(f:ℝ→ℝ≥0∞)(hf:Measurable f):
 (∫⁻X,actualSimpleSum (A.model g n X) W f ∂wpProbability G g n)=
 (∫⁻X,simpleSum H X W f ∂wpProbability G g n):=by
 simp only [wpProbability,lintegral_smul_measure]
 rw [(actual_simple_nn_integral A hcA T MI W0 Slices hg h11 h20 W f hf).2]

end WP.V5.AnnularMean
