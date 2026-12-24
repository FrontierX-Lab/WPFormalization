import Papers.WP.Proof.Local.ActualAnnularSimpleMean.Weight
import Papers.WP.Proof.Critical.TrueCutExpectation.KernelComparison
import Papers.WP.Proof.External.GenuineMarkedLengthCut

/-! The genuine actual length law with arbitrary Borel weights. The old
orbit objects serve only as a numerical catalogue and their known MI law;
no actual tuple is declared to satisfy their geometric orbitMem predicate. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
open Set MeasureTheory
open scoped Classical UpperHalfPlane MatrixGroups ENNReal BigOperators
namespace WP.V5.AnnularMean
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Stage1.TrueCutRecording WP.V5.Stage1.TrueCutExpectation
open WP.Geometry.HyperbolicCusps WP.Critical
variable {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
 {H:HyperbolicCurveGeometry.{u,v,w} G}(A:AmbientRealization H)(hcA:CompleteAmbient A)
 (T:MulticurveTopology.{u,v,w,z} G H)(MI:MirzakhaniIntegration G H T)
 {SB:SourceBundle A hcA}(W0:ClassicalWPSource SB)(Slices:ClassicalBorderedSlices W0)
 {g n:ℕ}

include MI Slices in
/-- Arbitrary NN Borel physical length tests on the SAME actual cut.
The ordinary law is supplied internally by its existing reviewed producer.
This is a weighted integral identity, not a desired count/statistical field. -/
theorem actual_shape_length_weighted_integral
 (beta:∀X:G.Moduli g n (fun _=>0),Fin n≃ParabolicCuspClass
   (WP.V5.Stage1.CoherentLift.chosenSourceLift (A.model g n X).surface).group)
 (hg:WP.Stable g n)(hLabels:SourceLabelsAgree A hcA beta W0 hg)
 (h11:(g,n)≠(1,1))(h20:(g,n)≠(2,0)){r:ℕ}(o:T.Orbit g n r)(W:ℝ)
 (F:(Fin r→ℝ)→ℝ≥0∞)(hF:Measurable F):
 Measurable (trueShapeLengthSum A hcA beta (T.cut o) W F) ∧
 (∫⁻X,trueShapeLengthSum A hcA beta (T.cut o) W F X ∂G.wpMeasure g n (fun _=>0))=
   ∫⁻X,T.orbitSum o (fun x=>cutLengthTest r W x*F x) X ∂G.wpMeasure g n (fun _=>0):=by
 have Law:=WP.V5.Stage1.TrueCutClassical.genuine_marked_length_cut A hcA W0 Slices beta hg
 have h:=Law hLabels h11 h20 r (T.cut o) (T.cut_stable o) (T.cut_connected o)
   (T.cut_euler o) W F hF
 refine ⟨h.1,?_⟩
 rw [h.2,MI.orbit_integral o hg h11 h20 (fun x=>cutLengthTest r W x*F x) ((cutLengthTest_measurable r W).mul hF)]
 congr 1
 simpa only [mul_assoc] using positive_box_kernel_eq r W
   (fun x=>F x*ENNReal.ofReal ((T.cut o).volumeProduct G x))

end WP.V5.AnnularMean
