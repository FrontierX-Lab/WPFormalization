import Papers.WP.Proof.Local.TwoCarrierFixedRootTypes.Types
import Papers.WP.Proof.Local.OrderedPairCut.Integration
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
universe u v w
namespace WP.V5.Stage1.PairTypedChild
open WP.External WP.V5.Local WP.V5.Local.CutSlot WP.V5.Local.TupleIntegral
open WP.V5.Stage1.PairFixedTypes WP.V5.Stage1.DisjointTemplate WP.V5.Stage1.TwoRootSplitFunctor

/-- The original ordered component types and slot degrees, with the
original physical cut eligibility and source-complexity cap. -/
def Condition {n r:ℕ}(D:MulticurveCutData n r)(M k1 k2:ℕ)(h a:Fin 2→ℕ)
    (roots:Fin 2→Fin D.components):Prop:=
  Matches D roots h a ∧ WP.V5.Stage1.PairCutCover.Eligible D M roots ∧
    Fintype.card (CarrierSide D (roots 0))=k1 ∧ Fintype.card (CarrierSide D (roots 1))=k2

/-- Full isomorphisms preserve the actual ordered type/slot filter. -/
theorem condition_isomorphism {n r:ℕ}(D E:MulticurveCutData n r)(I:D.Isomorphism E)
    (roots:Fin 2→Fin D.components)(M k1 k2:ℕ)(h a:Fin 2→ℕ):
    Condition D M k1 k2 h a roots↔Condition E M k1 k2 h a (fun i=>I.vertexEquiv (roots i)):=by
  have hm:=matches_isomorphism D E I roots (fun i=>I.vertexEquiv (roots i)) (fun _=>rfl) h a
  have hdegree(i:Fin 2):Fintype.card (CarrierSide D (roots i))=
      Fintype.card (CarrierSide E (I.vertexEquiv (roots i))):=
    Fintype.card_congr (rootSideEquiv I (show I.vertexEquiv (roots i)=I.vertexEquiv (roots i) from rfl))
  have he:WP.V5.Stage1.PairCutCover.Eligible D M roots↔
      WP.V5.Stage1.PairCutCover.Eligible E M (fun i=>I.vertexEquiv (roots i)):=by
    constructor
    · exact pair_eligible_transport I roots
    · intro h
      have hh:=pair_eligible_transport I.symm (fun i=>I.vertexEquiv (roots i)) h
      change WP.V5.Stage1.PairCutCover.Eligible D M (fun i=>I.vertexEquiv.symm (I.vertexEquiv (roots i))) at hh
      simpa only [Equiv.symm_apply_apply] using hh
  simp only [Condition,hm,he,hdegree]

open WP.External.HyperbolicPacking WP.V5.Local.Joint WP.V5.Local.Representation
open WP.V5.Local.WPSource WP.V5.Local.BorderedSource WP.V5.CutSupport WP.V5.GenuineChildCut
variable {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
 {H:HyperbolicCurveGeometry.{u,v,w} G}{A:AmbientRealization H}{hcA:CompleteAmbient A}
 {SB:SourceBundle A hcA}(W0:ClassicalWPSource SB)(S0:ClassicalBorderedSlices W0)
 {n r:ℕ}(D:MulticurveCutData n r)(st:∀c,WP.Stable (D.genus c) (D.boundaryCount c))

/-- Literal same-cut child observable at fixed two ordered carrier types.
It uses the original two actual component fibres and their common cut. -/
def typedPairObservable (M k1 k2:ℕ)(h a:Fin 2→ℕ)(R S:ℝ)(j k:ℕ)
    (f:(Fin j→PSL2)→ℝ≥0∞)(hf:Measurable f)
    (q:(Fin k→PSL2)→ℝ≥0∞)(hq:Measurable q)
    (t:CutModuli (W0:=W0) (D:=D) S0 st):ℝ≥0∞:=
  ∑roots:Fin 2→Fin D.components,if Condition D M k1 k2 h a roots then
    componentFibre W0 S0 D st R j f hf (roots 0) t*
      componentFibre W0 S0 D st S k q hq (roots 1) t else 0

end WP.V5.Stage1.PairTypedChild
