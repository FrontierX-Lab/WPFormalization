import Papers.WP.Proof.Local.FullTwoCarrierSource.EmptyVectors
import Papers.WP.Proof.Local.RawRootedFibre.Integrals

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Classical ENNReal
universe u v
namespace WP.V5.Stage1.FullPairSource
open WP.External WP.V5.Local WP.V5.Local.Joint WP.V5.Local.TupleIntegral
open WP.V5.RawFibre WP.V5.GenuineChildCut WP.V5.SourceUnbox WP.V5.Stage1.FullJointMatching
variable {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}(F:FibreFamily G)
 {k1 k2:ℕ}(p:FullSlotPattern (k1+k2))(hEmpty:p.blocks=∅)

/-- Literal signed empty-exterior source kernel, with the TWO genus/cusp
indices independent and a single shared physical pair-length array. It is
zero exactly when the original root stability domain is unavailable. -/
def emptySignedKernel (h0 h1 a0 a1:ℕ)
    (y:PositiveLengths (Fintype.card (EmptyPair p)))
    (R S:ℝ)(hR:0≤R)(hS:0≤S)(j k:ℕ)(hj:0<j)(hk:0<k)
    (f:BorelWindowTest R j)(q:BorelWindowTest S k):ℝ:=
  if st:WP.Stable h0 (a0+k1) ∧ WP.Stable h1 (a1+k2) then
    sourceWPIntegral F h0 a0 k1 st.1 (emptyFirstSourceLengths p hEmpty y).val
      (emptyFirstSourceLengths p hEmpty y).property R hR j hj f*
    sourceWPIntegral F h1 a1 k2 st.2 (emptySecondSourceLengths p hEmpty y).val
      (emptySecondSourceLengths p hEmpty y).property S hS k hk q
  else 0

/-- The original NN positive-part kernel keeps the two ofReal factors
SEPARATE. It does not clip the product of signed source integrals. -/
def emptyPositiveKernel (h0 h1 a0 a1:ℕ)
    (y:PositiveLengths (Fintype.card (EmptyPair p)))
    (R S:ℝ)(hR:0≤R)(hS:0≤S)(j k:ℕ)(hj:0<j)(hk:0<k)
    (f:BorelWindowTest R j)(q:BorelWindowTest S k):ℝ≥0∞:=
  if st:WP.Stable h0 (a0+k1) ∧ WP.Stable h1 (a1+k2) then
    ENNReal.ofReal (sourceWPIntegral F h0 a0 k1 st.1 (emptyFirstSourceLengths p hEmpty y).val
      (emptyFirstSourceLengths p hEmpty y).property R hR j hj (positiveTest f))*
    ENNReal.ofReal (sourceWPIntegral F h1 a1 k2 st.2 (emptySecondSourceLengths p hEmpty y).val
      (emptySecondSourceLengths p hEmpty y).property S hS k hk (positiveTest q))
  else 0

end WP.V5.Stage1.FullPairSource
