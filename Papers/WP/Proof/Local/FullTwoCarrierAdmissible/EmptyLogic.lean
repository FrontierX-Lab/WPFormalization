import Papers.WP.Proof.Local.FullTwoCarrierAdmissible.EmptyKernel
import Papers.WP.Proof.Local.EmptyTwoCarrierPool.Allocations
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
open WP.V5.Stage1.RootedMatchingIndex WP.V5.Stage1.JointCodeFibres WP.V5.Stage1.PositivePairSource
variable {n r k1 k2:ℕ}(D:MulticurveCutData n r)(rho:Fin 2→Fin D.components)
 (p:FullSlotPattern (k1+k2))(hEmpty:p.blocks=∅)(N:EmptyMatching D (rho 0) (rho 1) p hEmpty)

include p hEmpty N in
/-- Both ORIGINAL actual degrees are fixed by the complete physical labels. -/
theorem empty_root_degrees:
    Fintype.card (CarrierSide D (rho 0))=k1 ∧ Fintype.card (CarrierSide D (rho 1))=k2:=by
  constructor
  · simpa only [Fintype.card_fin] using Fintype.card_congr (emptyPhysicalFirst D (rho 0) (rho 1) p hEmpty N).symm
  · simpa only [Fintype.card_fin] using Fintype.card_congr (emptyPhysicalSecond D (rho 0) (rho 1) p hEmpty N).symm

variable {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}(F:FibreFamily G)
 (g B:ℕ)(x:PositiveLengths r)(R S:ℝ)(hR:0≤R)(hS:0≤S)(j k:ℕ)(hj:0<j)(hk:0<k)
 (f:BorelWindowTest R j)(q:BorelWindowTest S k)

/-- Nonzero exact b=0 kernel forces TRUE actual eligibility. All caps and
coverage are transported from the same whole matching, not assumed fields. -/
theorem empty_eligible_of_kernel_nonzero
    (hnz:emptyAdmissiblePositiveKernel F p hEmpty (D.genus (rho 0)) (D.genus (rho 1)) N.1 N.2.1
      g B x R S hR hS j k hj hk f q≠0):WP.V5.Stage1.PairCutCover.Eligible D B rho := by
  let E:=@emptyNominalCut n r k1 k2 p hEmpty N.2.1 (D.genus (rho 0)) (D.genus (rho 1)) N.1
  let J:RootedMatching D E rho (fun i:Fin 2=>i):=(toAllocation D rho p hEmpty N).2.2.2.2
  have hguard:CutAdmissible (g:=g) E ∧ (∀i:Fin 2,2*E.genus i+E.boundaryCount i≤B+2):=by
    by_contra hh
    dsimp only [E] at hh
    exact hnz (by simp only [emptyAdmissiblePositiveKernel,ite_eq_right hh])
  have hcap:=rooted_matching_type_cap E D (fun i:Fin 2=>i) rho
    (rootedSymmEquiv D E rho (fun i:Fin 2=>i) J) B hguard.2
  have hinj:Function.Injective rho:=by
    intro i j hij
    exact (J.property i).symm.trans ((congrArg J.val.vertexEquiv hij).trans (J.property j))
  refine ⟨hinj,hcap,?_⟩
  intro e
  rcases emptyMatching_all_roots D (rho 0) (rho 1) p hEmpty N (D.edgeVertex (e,0)) with he|he
  · exact ⟨0,0,he⟩
  · exact ⟨0,1,he⟩

end WP.V5.Stage1.FullPairAdmissible
