import Papers.WP.Proof.Local.SourceRootTypes.Values
import Papers.WP.Proof.Local.GlobalPatternEdges.Probability

/-! Actual original signed WP cases with the literal full bounded root-type
sum. The original full orientation index and ordered-edge r! remain intact. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
namespace WP.V5.RootType
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource WP.V5.Local.TupleIntegral
open WP.V5.RawFibre WP.V5.RecoveredSigned WP.V5.CutEdgeReindex WP.V5.PatternKernel
open WP.V5.SourceSlotRealization WP.Critical WP.V5.GenuineChildCut WP.V5.SignedCutIntegral
open WP.V5.NativeRootBudget
variable {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
 {H:HyperbolicCurveGeometry.{u,v,w} G}
 (F:FibreFamily G)(T:MulticurveTopology.{u,v,w,z} G H)(g n:ℕ)
 (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)

/-- SAME original case coefficient/measure, ALL bounded root types, ALL
original source patterns/matches, and ONE physical Jacobian. -/
def typeExpandedCase (f:BorelWindowTest R j)(q:CutCase T g n R j)
 (x:PositiveLengths q.1.val) : ℝ :=
 (caseCoefficient T g n R j q).toReal*
   rootTypeExpandedValue (T.cut q.2) g (T.cut_euler q.2) (T.cut_stable q.2) (rootCap R j)
     (fun c=>actualChildSignedFactor F (T.cut q.2) (T.cut_stable q.2) c
       x.val (fun i=>(x.property i).le) R hR j hj f)*∏i,x.val i

/-- Pointwise source identity, before any integrals are interchanged.
Actual matching fibres and root-type partitions supply every multiplicity. -/
theorem typeExpandedCase_eq_caseSigned (hLarge:rootCap R j+2<g)
 (f:BorelWindowTest R j)(q:CutCase T g n R j)(x:PositiveLengths q.1.val) :
 typeExpandedCase F T g n R hR j hj f q x=caseSigned F T g n R hR j hj f q x := by
 unfold typeExpandedCase
 rw [rootTypeExpandedValue_eq (T.cut q.2) g (T.cut_connected q.2)
   (T.cut_euler q.2) (T.cut_stable q.2) (rootCap R j) hLarge]
 rfl

end WP.V5.RootType
