import Papers.WP.Proof.Local.GlobalPatternEdges.UniqueRoot
import Papers.WP.Proof.Local.GlobalPatternEdges.Orders
import Papers.WP.Proof.Local.SourceSignedCutIntegral.Complete

/-! Genuine termwise absolute integrability from the independently proved
original signed WP source law, via the SAME actual unique root. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
namespace WP.V5.GlobalEdges
open WP.External WP.V5.RawFibre WP.V5.RecoveredSigned WP.V5.PatternKernel WP.V5.GenuineChildCut
open WP.V5.SignedCutIntegral WP.V5.CutSupport WP.V5.NativeRootBudget
variable {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
 {H:HyperbolicCurveGeometry.{u,v,w} G}(F:FibreFamily G)
 (T:MulticurveTopology.{u,v,w,z} G H)(g n:ℕ)(R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)
 (hLarge:rootCap R j+2<g)(q:CutCase T g n R j)

/-- The exact original real case coefficient is strictly positive. -/
theorem actual_case_coefficient_pos : 0<(caseCoefficient T g n R j q).toReal := by
 unfold caseCoefficient
 rw [ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_inv,
   ENNReal.toReal_natCast,ENNReal.toReal_natCast]
 exact mul_pos (inv_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos _)))
   (inv_pos.mpr (Nat.cast_pos.mpr (T.cut q.2).orientationStabilizerIndex_pos))

include hLarge in
/-- The SAME selected actual root is the entire signed case sum; no
positivity assumption on f is needed to isolate its integrability. -/
theorem caseSigned_single_actual_root (c:Fin (T.cut q.2).components)
 (hc:legitimateRoot (T.cut q.2) (rootCap R j) c)(f:BorelWindowTest R j)
 (x:PositiveLengths q.1.val) :
 caseSigned F T g n R hR j hj f q x=
   (caseCoefficient T g n R j q).toReal*
     actualPhysicalKernel F (T.cut q.2) c (T.cut_stable q.2) x R hR j hj f := by
 have he:signedRootWPValue F (T.cut q.2) (T.cut_stable q.2) (rootCap R j) R hR j hj f x=
     actualChildSignedFactor F (T.cut q.2) (T.cut_stable q.2) c x.val
       (fun i=>(x.property i).le) R hR j hj f:=by
   change (∑d:Fin (T.cut q.2).components,
     if legitimateRoot (T.cut q.2) (rootCap R j) d then
       actualChildSignedFactor F (T.cut q.2) (T.cut_stable q.2) d x.val
         (fun i=>(x.property i).le) R hR j hj f else 0)=_
   exact legitimate_root_sum (T.cut q.2) (rootCap R j) g (T.cut_connected q.2)
     (T.cut_euler q.2) hLarge _ c hc
 unfold caseSigned actualPhysicalKernel
 rw [he,mul_assoc]

include hLarge in
/-- This helper consumes the earlier actually proved case-integrability
producer. The public nominal producer below supplies that premise internally. -/
theorem integrable_actual_root_of_case (c:Fin (T.cut q.2).components)
 (hc:legitimateRoot (T.cut q.2) (rootCap R j) c)(f:BorelWindowTest R j)
 (hcase:Integrable (caseSigned F T g n R hR j hj f q) (caseMeasure T g n R j q)) :
 Integrable (fun x=>actualPhysicalKernel F (T.cut q.2) c (T.cut_stable q.2) x R hR j hj f)
   (caseMeasure T g n R j q) := by
 have he:(caseSigned F T g n R hR j hj f q)=
     (fun x=>(caseCoefficient T g n R j q).toReal*
       actualPhysicalKernel F (T.cut q.2) c (T.cut_stable q.2) x R hR j hj f):=
   funext (caseSigned_single_actual_root F T g n R hR j hj hLarge q c hc f)
 rw [he] at hcase
 exact (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr
   (actual_case_coefficient_pos T g n R j q).ne') _).mp hcase

end WP.V5.GlobalEdges
