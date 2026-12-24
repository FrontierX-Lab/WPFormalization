import Papers.WP.Proof.Local.FullTwoCarrierAdmissible.FullKernel
import Papers.WP.Proof.Local.FullTwoCarrierAdmissible.EmptyLogic
import Papers.WP.Proof.Local.TwoCarrierExactWP.NormalEligibility
import Papers.WP.Proof.Local.TwoRootPositiveSource.RootCaps
import Papers.WP.Proof.Local.TwoRootCodeFibres.Normalization

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Classical ENNReal
universe u v
namespace WP.V5.Stage1.FullPairAdmissible
open WP.External WP.V5.Local WP.V5.Local.CutSlot WP.V5.RawFibre WP.V5.GenuineChildCut WP.V5.SourceUnbox
open WP.V5.Stage1.FullJointMatching WP.V5.Stage1.EmptyPairPool WP.V5.Stage1.TwoCarrierExactWP
open WP.V5.Stage1.JointPositiveKernel WP.V5.Stage1.PooledPair
open WP.V5.Stage1.RootedMatchingIndex WP.V5.Stage1.JointCodeFibres WP.V5.Stage1.PositivePairSource
variable {n r k1 k2:ℕ}(D:MulticurveCutData n r)(rho:Fin 2→Fin D.components)
 (p:FullSlotPattern (k1+k2))(N:FullMatching D (rho 0) (rho 1) p)

include p N in
/-- Complete matching fixes both actual root degrees in either branch. -/
theorem full_root_degrees:
    Fintype.card (CarrierSide D (rho 0))=k1 ∧ Fintype.card (CarrierSide D (rho 1))=k2:=by
  rcases N with (⟨⟨hb⟩,M⟩|⟨⟨hb⟩,M⟩)
  · exact normal_root_degrees D (rho 0) (rho 1) (p.exterior hb) M
  · exact empty_root_degrees D rho p hb M

variable {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}(F:FibreFamily G)
 (g B:ℕ)(x:PositiveLengths r)(R S:ℝ)(hR:0≤R)(hS:0≤S)(j k:ℕ)(hj:0<j)(hk:0<k)
 (f:BorelWindowTest R j)(q:BorelWindowTest S k)

/-- Every nonzero complete admissible summand belongs to the SAME actual
eligible root pair. This proves ineligible roots contribute exactly zero. -/
theorem full_eligible_of_kernel_nonzero
    (hnz:fullAdmissiblePositiveKernel F D (rho 0) (rho 1) p N g B x R S hR hS j k hj hk f q≠0):
    WP.V5.Stage1.PairCutCover.Eligible D B rho:=by
  rcases N with (⟨⟨hb⟩,M⟩|⟨⟨hb⟩,M⟩)
  · exact normal_eligible_of_kernel_nonzero F D rho B (p.exterior hb) M x R S hR hS j k hj hk f q hnz
  · exact empty_eligible_of_kernel_nonzero D rho p hb M F g B x R S hR hS j k hj hk f q hnz

end WP.V5.Stage1.FullPairAdmissible
