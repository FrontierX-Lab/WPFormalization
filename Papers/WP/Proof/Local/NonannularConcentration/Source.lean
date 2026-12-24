import Papers.WP.Proof.Local.NonannularConcentration.Positive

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

open WP.V5.ExcessTypes WP.V5.PlanarLimit WP.V5.RootRegularity WP.V5.OuterAssembly WP.V5.CutEdgeReindex

open WP.V5.RootLength WP.V5.ExcessTypes WP.V5.PlanarLimit WP.V5.GenuineChildCut
open WP.V5.OuterAssembly WP.V5.AnnularMean WP.V5.Stage1.AnnularBound
open WP.V5.RootLength

open WP.V5.Stage1.TwoRootWeighted WP.V5.Stage1.AttachmentPrinted
open WP.V5.Stage1.PairGlobalUpper WP.V5.Stage1.GlobalPairWP
open WP.V5.Stage1.NonannularPairPartition WP.V5.Stage1.NonannularPrintedMean
open WP.V5.Stage1.NonannularVariance WP.V5.Local.ParabolicMean WP.V5.OuterSigned

include W0 S in
/-- Genuine actual positive-test concentration: the disjoint coefficient
one bound and the actual O(1/g) overlap are consumed, rather than assumed. -/
theorem original_nonnegative_nonannular_centered_l2
    (T : MulticurveTopology.{0,v,w,z} G H) (FH : FixedFrameHaarGeometry)
    (gs ns : ℕ→ℕ) (hs : ∀m,WP.Stable (gs m) (ns m))
    (hg : Tendsto gs atTop atTop) (lam : ℝ) (hlam : 0<lam)
    (hd : Tendsto (fun m=>(ns m : ℝ)/(gs m : ℝ)) atTop (𝓝 lam))
    (R : ℝ) (hR : 0≤R) (j : ℕ) (hj : 0<j) (f : BorelWindowTest R j)
    (hfpos : ∀a,0≤f.val a) :
    (∀ᶠm in atTop,MemLp (fun X : G.Moduli (gs m) (ns m) (fun _=>0)=>
      sourceSigned (A.model (gs m) (ns m) X) (hcA (gs m) (ns m) X)
        (SB.regularity (gs m) (ns m) (hs m) X) R j (extendWindowTest f.val)/
        (2*Real.pi*(2*(gs m : ℝ)-2+(ns m : ℝ)))) 2 (wpProbability G (gs m) (ns m))) ∧
    Tendsto (fun m=>∫X : G.Moduli (gs m) (ns m) (fun _=>0),
      ((sourceSigned (A.model (gs m) (ns m) X) (hcA (gs m) (ns m) X)
          (SB.regularity (gs m) (ns m) (hs m) X) R j (extendWindowTest f.val)/
          (2*Real.pi*(2*(gs m : ℝ)-2+(ns m : ℝ))))-
        ∫Y : G.Moduli (gs m) (ns m) (fun _=>0),
          sourceSigned (A.model (gs m) (ns m) Y) (hcA (gs m) (ns m) Y)
            (SB.regularity (gs m) (ns m) (hs m) Y) R j (extendWindowTest f.val)/
            (2*Real.pi*(2*(gs m : ℝ)-2+(ns m : ℝ)))
          ∂wpProbability G (gs m) (ns m))^2 ∂wpProbability G (gs m) (ns m)) atTop (𝓝 (0 : ℝ)) :=by
  obtain ⟨F,hF,_hExact⟩:=WP.V5.RootFunctional.exists_original_probability_literal_W7.{0,v,w,z} W0 S
  exact actual_nonnegative_nonannular_concentration W0 S F hF T FH gs ns hs hg lam hlam hd
    R hR j hj f hfpos

end WP.V5.Stage1.NonannularConcentration
