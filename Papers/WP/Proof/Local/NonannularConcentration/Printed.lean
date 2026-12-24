import Papers.WP.Proof.Local.TwoRootGlobalAttachmentUpper.Global
import Papers.WP.Proof.Local.SourceAttachmentPrinted.Integral
import Papers.WP.Proof.Local.PrintedPlanarNN.Series

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe v w z
open Set MeasureTheory Filter
open scoped Classical UpperHalfPlane MatrixGroups ENNReal BigOperators Topology
namespace WP.V5.Stage1.NonannularConcentration
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation
open WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource WP.V5.Local.WPSource
open WP.V5.GenuineChildCut WP.V5.CutSupport WP.V5.ActualSupportFunctor WP.V5.NativeRootBudget
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.OriginalMarkedCut WP.V5.Stage1.TrueCutRecording
open WP.V5.CutComponentFamily WP.Geometry.HyperbolicCusps
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut
open WP.V5.RawFibre WP.V5.SignedCutIntegral WP.V5.ActualCutFibres WP.V5.ActualSignedFibre
open WP.V5.Local.TupleIntegral WP.V5.Local.CutSlot WP.V5.BoundaryRelabelProposal.Actual
open WP.V5.CoefficientsVolume WP.V5.CoefficientsVolume.Continuation WP.Task2.CoefficientsWindows
variable {P:PsiTheory}{G:WeilPeterssonGeometry.{0,v} P}
 {H:HyperbolicCurveGeometry.{0,v,w} G}{A:AmbientRealization H}{hcA:CompleteAmbient A}
 {SB:SourceBundle A hcA}(W0:ClassicalWPSource SB)(S:ClassicalBorderedSlices W0)
 (F:FibreFamily G)
 (hF:∀(g n:ℕ)(st:WP.Stable g n)(L:Fin n→ℝ)(hL:∀i,0≤L i)
  (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j)
  (rho:MarkedRepresentation (W0.typeData g n st).referencePeripheral L),
  F g n st L hL R hR j hj f
   ((S.typeSource g n st).toOriginal L hL (toModuli rho))=
    signedFibre (representedCoreGroup (W0.typeData g n st).referencePeripheral L rho)
      R j (extendWindowTest f.val))

open WP.V5.ExcessTypes WP.V5.PlanarLimit WP.V5.RootRegularity WP.V5.OuterAssembly WP.V5.CutEdgeReindex

open WP.V5.RootLength WP.V5.ExcessTypes WP.V5.PlanarLimit WP.V5.GenuineChildCut
open WP.V5.OuterAssembly WP.V5.AnnularMean WP.V5.Stage1.AnnularBound
open WP.V5.RootLength

open WP.V5.Stage1.TwoRootWeighted WP.V5.Stage1.AttachmentPrinted
open WP.V5.Stage1.PairGlobalUpper WP.V5.Stage1.GlobalPairWP
include hF in
/-- The entire NN attachment expression is the SAME actual F printed
n-scale first moment; every k! and independent-slot Jacobian is retained. -/
theorem actual_global_attachment_eq_printed
    (lam : ℝ) (hlam : 0<lam) (R : ℝ) (hR : 0≤R)
    (j : ℕ) (hj : 0<j) (f : BorelWindowTest R j) :
    (∑'k,∑'a,if st : WP.Stable 0 (a+k) then
      ∑i : Fin k,∫⁻L : PositiveLengths k,
        ENNReal.ofReal (attachmentDensity P G lam a L i
          (sourceWPIntegral F 0 a k st L.val L.property R hR j hj (positiveTest f)))*
          ∏s,ENNReal.ofReal (L.val s) ∂positiveLengthMeasure else 0)=
      ENNReal.ofReal (fullPrintedPlanarFormula F lam R hR j hj (positiveTest f)):=by
  rw [←WP.V5.PrintedPlanarNN.actual_printed_nn_sum_eq W0 S F hF lam hlam R hR j hj f]
  apply tsum_congr
  intro k
  apply tsum_congr
  intro a
  split_ifs with st
  · exact actual_source_attachment_integrals_for_measure W0 S F hF a k st lam hlam R hR j hj f
      positiveLengthMeasure
  · rfl

include hF in
/-- The actual disjoint positive source pair has coefficient-one limsup
upper bound by the two SAME full printed first moments. -/
theorem actual_disjoint_pair_printed_upper
    (T : MulticurveTopology.{0,v,w,z} G H)
    (R Srad : ℝ) (hR : 0≤R) (hS : 0≤Srad) (j k : ℕ) (hj : 0<j) (hk : 0<k)
    (f : BorelWindowTest R j) (q : BorelWindowTest Srad k)
    (gs ns : ℕ→ℕ) (hs : ∀m,WP.Stable (gs m) (ns m))
    (hg : Tendsto gs atTop atTop) (lam : ℝ) (hlam : 0<lam)
    (hd : Tendsto (fun m=>(ns m : ℝ)/(gs m : ℝ)) atTop (𝓝 lam)) :
    ∀eps : ℝ,0<eps→∀ᶠm in atTop,
      ENNReal.ofReal ((cuspVolume G (gs m) (ns m)*(ns m : ℝ)^2)⁻¹)*
        (∫⁻X,originalDisjointPairSum (SB:=SB) A hcA (hs m) R Srad j k
          (fun a=>ENNReal.ofReal (extendWindowTest f.val a))
          (fun a=>ENNReal.ofReal (extendWindowTest q.val a)) X
          ∂G.wpMeasure (gs m) (ns m) (fun _=>0))≤
      ENNReal.ofReal (fullPrintedPlanarFormula F lam R hR j hj (positiveTest f))*
      ENNReal.ofReal (fullPrintedPlanarFormula F lam Srad hS k hk (positiveTest q))+
        ENNReal.ofReal eps:=by
  have hsource:=original_disjoint_source_global_attachment_upper W0 S F hF T
    R Srad hR hS j k hj hk f q gs ns hs hg lam hlam hd
  simpa only [actual_global_attachment_eq_printed W0 S F hF lam hlam] using hsource

end WP.V5.Stage1.NonannularConcentration
