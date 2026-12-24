import Papers.WP.Proof.Local.FullTwoCarrierMatching.FullWeights
import Papers.WP.Proof.Local.FullTwoCarrierAdmissible.EmptyKernel
import Papers.WP.Proof.Local.TwoRootIndependentKernel.Admissible

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Classical ENNReal
universe u v
namespace WP.V5.Stage1.FullPairAdmissible
open WP.External WP.Critical WP.V5.Local WP.V5.Local.Joint WP.V5.Local.TupleIntegral
open WP.V5.RawFibre WP.V5.GenuineChildCut WP.V5.SourceUnbox WP.V5.CutEdgeReindex
open WP.V5.Stage1.FullJointMatching WP.V5.Stage1.JointPositiveKernel WP.V5.Stage1.PooledPair
variable {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}(F:FibreFamily G)
 {n r k1 k2:ℕ}(D:MulticurveCutData n r)(c d:Fin D.components)
 (p:FullSlotPattern (k1+k2))(M:FullMatching D c d p)(g B:ℕ)(x:PositiveLengths r)
 (R S:ℝ)(hR:0≤R)(hS:0≤S)(j k:ℕ)(hj:0<j)(hk:0<k)
 (f:BorelWindowTest R j)(q:BorelWindowTest S k)

/-- The SAME complete matching inventory with the actual original Euler,
connectivity and separate root-budget guards; b=0 is retained exactly. -/
def fullAdmissiblePositiveKernel:ℝ≥0∞:=
  match M with
  | Sum.inl ⟨b,N⟩=>
    admissiblePositiveKernel F g B (p.exterior b.down)
      (completeAllocationMatchingEquiv D c d (p.exterior b.down) N).1
      (completeAllocationMatchingEquiv D c d (p.exterior b.down) N).2.1
      x R S hR hS j k hj hk f q
  | Sum.inr ⟨b,N⟩=>
    emptyAdmissiblePositiveKernel F p b.down (D.genus c) (D.genus d) N.1 N.2.1 g B x R S hR hS j k hj hk f q

end WP.V5.Stage1.FullPairAdmissible
