import Papers.WP.Proof.Local.ActualCompleteKernelMean.Transfer
import Papers.WP.Proof.Local.SourcePositiveOrthant.Exterior

/-! Uniform signed mean for one original source pattern, with its ACTUAL
I_f and complete genus/cusp kernel. All numerical convergence is discharged. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
open Set Filter MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators Topology
namespace WP.V5.CompleteMean
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource WP.V5.Local.TupleIntegral
open WP.V5.RawFibre WP.V5.RecoveredSigned WP.V5.CutEdgeReindex WP.V5.SlotMatching
open WP.V5.SourceSlotRealization WP.Critical WP.V5.Stage1.RootedClasses WP.V5.SourceLabels WP.V5.GlobalAllocation
open WP.V5.Spectral WP.V5.GenuineChildCut WP.V5.RootRegularity WP.V5.Stage1.RootedGenus WP.V5.Stage1.LeadingLimit
open WP.V5.RootFunctional WP.V5.NativeRootBudget WP.V5.OuterAssembly
variable {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
 {H:HyperbolicCurveGeometry.{u,v,w} G}{A:AmbientRealization H}{hc:CompleteAmbient A}
 {SB:SourceBundle A hc}(W0:ClassicalWPSource SB)(S:ClassicalBorderedSlices W0)
 (F:FibreFamily G)
 (hF:∀(a b:ℕ)(st:WP.Stable a b)(L:Fin b→ℝ)(hL:∀i,0≤L i)
   (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j)
   (rho:MarkedRepresentation (W0.typeData a b st).referencePeripheral L),
   F a b st L hL R hR j hj f
     ((S.typeSource a b st).toOriginal L hL (toModuli rho))=
     WP.V5.ActualSignedFibre.signedFibre
       (WP.V5.ActualCutFibres.representedCoreGroup
         (W0.typeData a b st).referencePeripheral L rho) R j (extendWindowTest f.val))

include hF in
/-- The LITERAL all-allocation pattern integral equals its source box value,
with genuine integrability on the entire positive orthant, all n retained. -/
theorem literal_pattern_integral_unboxed
 (T:MulticurveTopology.{u,v,w,z} G H)(g n:ℕ)(hg:WP.Stable g n)
 (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(hLarge:rootCap R j+2<g)
 {k:ℕ}(p:SlotPattern k)(h a:ℕ)(st:WP.Stable h (a+k))(hBudget:2*h+a+k≤rootCap R j+2)
 (f:BorelWindowTest R j):
 Integrable (fun y=>literalExteriorKernel (n:=n) p F g h a st y R hR j hj f) positiveLengthMeasure ∧
 literalPatternIntegral (n:=n) p F g h a st R hR j hj f=
  ∫y,literalExteriorKernel (n:=n) p F g h a st y R hR j hj f
   ∂orderedLengthMeasure (Fintype.card p.Edge) (4*R*(2*(j:ℝ)+(2*(j:ℝ))^2)):=by
 let _ : Finite (WP.V5.ExteriorSource.ExteriorAllocation p g n h a):=
  WP.V5.ExteriorSource.finiteExteriorAllocation p g n h a st
 let _ : Fintype (WP.V5.ExteriorSource.ExteriorAllocation p g n h a):=Fintype.ofFinite _
 have hE(E:WP.V5.ExteriorSource.ExteriorAllocation p g n h a):=
  WP.V5.SourceUnbox.actual_exterior_integral_unboxed p W0 S F hF T g h a st
   hg R hR j hj hLarge f hBudget E
 have he:(fun y:PositiveLengths (Fintype.card p.Edge)=>literalExteriorKernel (n:=n) p F g h a st y R hR j hj f)=
  (fun y=>(∑E:WP.V5.ExteriorSource.ExteriorAllocation p g n h a,
   WP.V5.SourceLabels.exteriorPhysicalKernel p F g h a st E y R hR j hj f)/cuspVolume G g n):=by
   funext y
   exact literal_kernel_eq_sum p F g h a st y R hR j hj f
 have hi:Integrable (fun y:PositiveLengths (Fintype.card p.Edge)=>
  ∑E:WP.V5.ExteriorSource.ExteriorAllocation p g n h a,
   WP.V5.SourceLabels.exteriorPhysicalKernel p F g h a st E y R hR j hj f) positiveLengthMeasure:=
  integrable_finsetSum _ (fun E _=>(hE E).1)
 constructor
 · rw [he]
   exact hi.div_const _
 · unfold literalPatternIntegral
   rw [he,integral_div,integral_div,orderedLengthMeasure,
    integral_finsetSum _ (fun E _=>(hE E).1),
    integral_finsetSum _ (fun E _=>(hE E).1.integrableOn)]
   congr 1
   apply Finset.sum_congr rfl
   intro E _hE
   exact (hE E).2

end WP.V5.CompleteMean
