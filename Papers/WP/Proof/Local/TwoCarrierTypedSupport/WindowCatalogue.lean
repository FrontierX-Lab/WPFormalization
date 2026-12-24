import Papers.WP.Proof.Local.TwoCarrierTypedSupport.ByCut
import Papers.WP.Proof.Local.TwoCarrierTypedSupport.Reindex
import Papers.WP.Proof.Local.TwoCarrierTypedChild.WindowObjects
import Papers.WP.Proof.Local.GlobalPairWindows.WindowFactorial
import Papers.WP.Proof.Local.ActualWindowRecords.Factorial

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical Pointwise ENNReal BigOperators
namespace WP.V5.Stage1.PairTypedSupport
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.OriginalMarkedCut WP.V5.Stage1.TrueCutRecording
open WP.V5.CutSupport WP.V5.WindowRecords WP.V5.BoundedCodes WP.V5.CarrierRootedCut WP.V5.ActualSupportFunctor
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut WP.Geometry.HyperbolicCusps
variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ) (l : SL2Lift (sourceDeck B.surface))
local instance typedWindowCatalogueDiscrete : DiscreteTopology l.group:=source_lift_discrete B.surface l
local instance typedWindowCatalogueFree : IsCancelSMul l.group ℍ:=source_lift_free B.surface l
variable {n r : ℕ} (beta : Fin n≃ParabolicCuspClass l.group) {W : ℝ} (F : ShortCatalogue B W)

open WP.V5.Stage1.PairTypedChild WP.V5.Stage1.PhysicalPairCut WP.V5.Stage1.GlobalPairWindows

/-- The literal typed native-pair sum on the canonical enumeration of
an ORIGINAL physical curve catalogue. -/
def typedCataloguePairSum (h:DeckRegularity B.surface)(M k1 k2:ℕ)(typeGenus typeCusps:Fin 2→ℕ)
    (R S:ℝ)(j k:ℕ)(f:(Fin j→PSL2)→ℝ≥0∞)(q:(Fin k→PSL2)→ℝ≥0∞):ℝ≥0∞:=
  ∑'roots:OrderedRoots B hc l beta (nativeEdges B hc l F.val) (nativeEdges_injective B hc l F.val)
    (nativeEdges_simple B hc l F.val F.property.2.1) (nativeEdges_disjoint B hc l F.val F.property.2.2) M,
    if Condition (cutData B hc l (nativeEdges B hc l F.val) (nativeEdges_injective B hc l F.val)
        (nativeEdges_simple B hc l F.val F.property.2.1) (nativeEdges_disjoint B hc l F.val F.property.2.2) beta)
        M k1 k2 typeGenus typeCusps roots.val then
      rootProduct B hc l beta (nativeEdges B hc l F.val) (nativeEdges_injective B hc l F.val)
        (nativeEdges_simple B hc l F.val F.property.2.1) (nativeEdges_disjoint B hc l F.val F.property.2.2)
        h M R S j k f q roots else 0

/-- The full Window sum and its eligible-root subtype form agree
exactly; impossible type/eligibility branches are genuinely zero. -/
theorem typed_window_sum_ordered (h:DeckRegularity B.surface)(M k1 k2:ℕ)(typeGenus typeCusps:Fin 2→ℕ)
    (R S:ℝ)(j k:ℕ)(f:(Fin j→PSL2)→ℝ≥0∞)(q:(Fin k→PSL2)→ℝ≥0∞)(w:Window B r W):
    typedWindowPairSum B hc h l beta M k1 k2 typeGenus typeCusps R S j k f q ⟨r,w⟩=
    ∑'roots:OrderedRoots B hc l beta (nativeTuple B hc l w) (nativeTuple_injective B hc l w)
      (nativeTuple_simple B hc l w) (nativeTuple_disjoint B hc l w) M,
      if Condition (descriptor B hc l beta w) M k1 k2 typeGenus typeCusps roots.val then
        rootProduct B hc l beta (nativeTuple B hc l w) (nativeTuple_injective B hc l w)
          (nativeTuple_simple B hc l w) (nativeTuple_disjoint B hc l w) h M R S j k f q roots else 0:=by
  let D:=descriptor B hc l beta w
  let v: (Fin 2→Fin D.components)→ℝ≥0∞:=fun roots=>
    actualFibre R j f (actualComponentCoreGroup B hc h l (nativeTuple B hc l w) (nativeTuple_injective B hc l w)
      (nativeTuple_simple B hc l w) (nativeTuple_disjoint B hc l w) beta (roots 0))*
    actualFibre S k q (actualComponentCoreGroup B hc h l (nativeTuple B hc l w) (nativeTuple_injective B hc l w)
      (nativeTuple_simple B hc l w) (nativeTuple_disjoint B hc l w) beta (roots 1))
  have hsupport:Function.support (fun roots=>if Condition D M k1 k2 typeGenus typeCusps roots then v roots else 0)⊆
      {roots|PairCutCover.Eligible D M roots}:=by
    intro roots hn
    by_cases ht:Condition D M k1 k2 typeGenus typeCusps roots
    · exact ht.2.1
    · exact False.elim (hn (ite_eq_right ht))
  unfold typedWindowPairSum
  rw [←tsum_fintype (L:=.unconditional _)]
  exact (tsum_subtype_eq_of_support_subset hsupport).symm

/-- A real Window reordering preserves the same entire pieces, each
ordered type and both fibre values. This is the precise input to r!. -/
theorem typed_window_eq_catalogue (h:DeckRegularity B.surface)(M k1 k2:ℕ)(typeGenus typeCusps:Fin 2→ℕ)
    (R S:ℝ)(j k:ℕ)(f:(Fin j→PSL2)→ℝ≥0∞)(q:(Fin k→PSL2)→ℝ≥0∞)
    (s:{s:Window B r W//windowCatalogue B s=F.val}):
    typedWindowPairSum B hc h l beta M k1 k2 typeGenus typeCusps R S j k f q ⟨r,s.val⟩=
      typedCataloguePairSum B hc l beta F h M k1 k2 typeGenus typeCusps R S j k f q:=by
  rw [typed_window_sum_ordered B hc l beta h M k1 k2 typeGenus typeCusps R S j k f q s.val]
  let e:=windowPairEquiv B hc l beta F s M
  refine (e.tsum_eq (fun roots=>
    if Condition (descriptor B hc l beta s.val) M k1 k2 typeGenus typeCusps roots.val then
      rootProduct B hc l beta (nativeTuple B hc l s.val) (nativeTuple_injective B hc l s.val)
        (nativeTuple_simple B hc l s.val) (nativeTuple_disjoint B hc l s.val) h M R S j k f q roots else 0)).symm.trans ?_
  unfold typedCataloguePairSum
  apply tsum_congr
  intro roots
  have ht:=condition_same_cut B hc l beta
    (nativeEdges B hc l F.val) (nativeEdges_injective B hc l F.val)
    (nativeEdges_simple B hc l F.val F.property.2.1) (nativeEdges_disjoint B hc l F.val F.property.2.2)
    (nativeTuple B hc l s.val) (nativeTuple_injective B hc l s.val)
    (nativeTuple_simple B hc l s.val) (nativeTuple_disjoint B hc l s.val)
    (catalogue_window_cut_eq B hc l F s) M k1 k2 typeGenus typeCusps roots.val
  have ht':Condition (cutData B hc l (nativeEdges B hc l F.val) (nativeEdges_injective B hc l F.val)
      (nativeEdges_simple B hc l F.val F.property.2.1) (nativeEdges_disjoint B hc l F.val F.property.2.2) beta)
      M k1 k2 typeGenus typeCusps roots.val↔
      Condition (descriptor B hc l beta s.val) M k1 k2 typeGenus typeCusps (e roots).val:=ht
  by_cases hT:Condition (cutData B hc l (nativeEdges B hc l F.val) (nativeEdges_injective B hc l F.val)
      (nativeEdges_simple B hc l F.val F.property.2.1) (nativeEdges_disjoint B hc l F.val F.property.2.2) beta)
      M k1 k2 typeGenus typeCusps roots.val
  · exact (ite_eq_left (ht'.mp hT)).trans
      ((window_pair_value B hc l beta F h s M roots R S j k f q).symm.trans (ite_eq_left hT).symm)
  · exact (ite_eq_right (fun hh=>hT (ht'.mpr hh))).trans (ite_eq_right hT).symm

end WP.V5.Stage1.PairTypedSupport
