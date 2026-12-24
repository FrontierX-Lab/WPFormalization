import Papers.WP.Proof.Local.TwoCarrierSignedSpatial.Parts
import Papers.WP.Proof.Local.TwoCarrierSignedSpatial.WPFinite

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
universe u v w
namespace WP.V5.Stage1.PairSigned
open WP.External WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.SignedRecords WP.V5.BoundedCodes
open WP.V5.Local.SupportConjugation WP.V5.Stage1.CoherentLift WP.V5.Stage1.FinitePrimitive
open WP.V5.RawFibre WP.V5.Local.TupleIntegral WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Stage1.GlobalPairWP
variable {P:PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
 {H:HyperbolicCurveGeometry.{u,v,w} G}(A:AmbientRealization H)(hcA:CompleteAmbient A)
 {SB:SourceBundle A hcA}{g n:ℕ}(hs:WP.Stable g n)

/-- The actual source's signed ordered disjoint physical pair statistic,
using the SAME existing minimal-support creator as originalDisjointPairSum. -/
def originalSignedDisjointPairSum (R S:ℝ)(j k:ℕ)
    (f:(Fin j→PSL2)→ℝ)(q:(Fin k→PSL2)→ℝ)(X:G.Moduli g n (fun _=>0)):ℝ:=
  physicalSignedPairSum (A.model g n X) (hcA g n X) (SB.regularity g n hs X)
    (originalSupportingPieces (A.model g n X) (hcA g n X)
      (chosenSourceLift (A.model g n X).surface)) R S j k f q

/-- Exact pointwise polarization on the original WP source; cusp labels
and all physical fibre integrability are constructed internally. -/
theorem original_signed_pair_parts (W0:ClassicalWPSource SB)
    (R S:ℝ)(hR:0≤R)(hS:0≤S)(j k:ℕ)(f:BorelWindowTest R j)(q:BorelWindowTest S k)
    (X:G.Moduli g n (fun _=>0)):
    originalSignedDisjointPairSum (SB:=SB) A hcA hs R S j k (extendWindowTest f.val) (extendWindowTest q.val) X=
      (originalDisjointPairSum (SB:=SB) A hcA hs R S j k
        (fun a=>ENNReal.ofReal (extendWindowTest f.val a))
        (fun a=>ENNReal.ofReal (extendWindowTest q.val a)) X).toReal-
      (originalDisjointPairSum (SB:=SB) A hcA hs R S j k
        (fun a=>ENNReal.ofReal (extendWindowTest f.val a))
        (fun a=>ENNReal.ofReal (-extendWindowTest q.val a)) X).toReal-
      (originalDisjointPairSum (SB:=SB) A hcA hs R S j k
        (fun a=>ENNReal.ofReal (-extendWindowTest f.val a))
        (fun a=>ENNReal.ofReal (extendWindowTest q.val a)) X).toReal+
      (originalDisjointPairSum (SB:=SB) A hcA hs R S j k
        (fun a=>ENNReal.ofReal (-extendWindowTest f.val a))
        (fun a=>ENNReal.ofReal (-extendWindowTest q.val a)) X).toReal:=by
  let B:=A.model g n X
  let l:=chosenSourceLift B.surface
  let SP:=originalSupportingPieces B (hcA g n X) l
  have he:=(actual_signed_pair_parts B (hcA g n X) (SB.regularity g n hs X) l
    (sourceCuspEquiv W0 g n hs X) SP R S hR hS j k f q).2
  simp_rw [physical_pair_mass_eq_double] at he
  exact he

end WP.V5.Stage1.PairSigned
