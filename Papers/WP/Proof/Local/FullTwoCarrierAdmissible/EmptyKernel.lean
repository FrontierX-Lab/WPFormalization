import Papers.WP.Proof.Local.FullTwoCarrierSource.EmptyKernels
import Papers.WP.Proof.Local.TwoCarrierExactWP.Catalogue

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Classical ENNReal
universe u v
namespace WP.V5.Stage1.FullPairAdmissible
open WP.V5.RawFibre
open WP.External WP.V5.Local WP.V5.Local.Joint WP.V5.Local.TupleIntegral
open WP.V5.GenuineChildCut WP.V5.SourceUnbox WP.V5.Stage1.FullJointMatching
open WP.V5.Stage1.FullPairSource WP.V5.Stage1.TwoCarrierExactWP
variable {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}(F:FibreFamily G)
 {n r k1 k2:ℕ}(p:FullSlotPattern (k1+k2))(hEmpty:p.blocks=∅)
 (h0 h1:ℕ)(cs:Fin n→Fin 2)(e:Fin r≃Fin (Fintype.card (EmptyPair p)))

/-- Exact original finite cut tests in b=0: stable/connected/Euler and
both separate root budgets. They contain no statistical result field. -/
def emptyAdmissiblePositiveKernel (g M:ℕ)(x:PositiveLengths r)
    (R S:ℝ)(hR:0≤R)(hS:0≤S)(j k:ℕ)(hj:0<j)(hk:0<k)
    (f:BorelWindowTest R j)(q:BorelWindowTest S k):ℝ≥0∞:=
  let E:=@emptyNominalCut n r k1 k2 p hEmpty e h0 h1 cs
  if CutAdmissible (g:=g) E ∧ (∀i:Fin 2,2*E.genus i+E.boundaryCount i≤M+2) then
    emptyPositiveKernel F p hEmpty h0 h1 (WP.Critical.cutCuspHistogram cs 0)
      (WP.Critical.cutCuspHistogram cs 1) (WP.V5.CutEdgeReindex.positiveLengthEquiv e.symm x)
      R S hR hS j k hj hk f q
  else 0

end WP.V5.Stage1.FullPairAdmissible
