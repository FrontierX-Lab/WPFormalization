import Papers.WP.Proof.Local.SourceMeanScaling.Functional

/-! The actual generic child law yields a true zero NN product integral for
all excess-complexity components. No arbitrary full-cover area is assumed. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe v w z
open Set MeasureTheory
open scoped Classical UpperHalfPlane MatrixGroups ENNReal BigOperators
namespace WP.V5.MeanScale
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

include W0 S in
/-- ONE actual source family before ALL tests, sequences and finite positive
densities; the original area-normalized WP expectation converges uniformly
over ALL original unit-bounded Borel window tests to the FULL printed formula on actual positive orthants. -/
theorem exists_actual_full_printed_mean_bounded_model:
 ∃F:FibreFamily G,
 (∀(a b:ℕ)(st:WP.Stable a b)(L:Fin b→ℝ)(hL:∀i,0≤L i)
   (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j)
   (rho:WP.V5.Local.BorderedWP.MarkedRepresentation (W0.typeData a b st).referencePeripheral L),
   F a b st L hL R hR j hj f
     ((S.typeSource a b st).toOriginal L hL (WP.V5.Local.BorderedWP.toModuli rho))=
     WP.V5.ActualSignedFibre.signedFibre
       (WP.V5.ActualCutFibres.representedCoreGroup
         (W0.typeData a b st).referencePeripheral L rho) R j (extendWindowTest f.val)) ∧
 ∀(T:MulticurveTopology.{0,v,w,z} G H)(_MI:MirzakhaniIntegration G H T)
 (gs ns:ℕ→ℕ)(hs:∀m,WP.Stable (gs m) (ns m)),Filter.Tendsto gs Filter.atTop Filter.atTop→
 ∀lam:ℝ,0<lam→Filter.Tendsto (fun m=>(ns m:ℝ)/(gs m:ℝ)) Filter.atTop (nhds lam)→
 ∀(R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j),∀C:ℝ,0≤C→∀eps:ℝ,0<eps→∃N:ℕ,∀m≥N,
 ∀f:BorelWindowTest R j,(∀t,|f.val t|≤C)→
 |WP.V5.Local.TupleIntegral.prelimitWindowIntegral SB (gs m) (ns m) (hs m) R j f.val-
   fullPrintedLimitFunctional F lam R hR j hj f|≤eps:=by
 obtain ⟨F,hRep,hMean⟩:=WP.V5.RootLength.exists_actual_full_printed_mean_model W0 S SB
 refine ⟨F,hRep,?_⟩
 intro T MI gs ns hs hg lam hlam hd R hR j hj C hC eps heps
 have hr:0<C+1:=by positivity
 obtain ⟨N,hN⟩:=hMean T MI gs ns hs hg lam hlam hd R hR j hj (eps/(C+1)) (div_pos heps hr)
 refine ⟨N,?_⟩
 intro m hm f hf
 obtain ⟨q,hq,he⟩:=exists_unit_rescaling f C hC hf
 rw [he,prelimitWindowIntegral_scale,fullPrintedLimitFunctional_scale W0 S F hRep,
  ←mul_sub,abs_mul,abs_of_pos hr]
 calc
  _≤(C+1)*(eps/(C+1)):=mul_le_mul_of_nonneg_left (hN m hm q hq) hr.le
  _=eps:=mul_div_cancel₀ eps hr.ne'

end WP.V5.MeanScale
