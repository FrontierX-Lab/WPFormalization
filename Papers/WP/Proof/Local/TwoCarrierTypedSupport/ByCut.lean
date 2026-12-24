import Papers.WP.Proof.Local.TwoCarrierTypedSupport.Support
import Papers.WP.Proof.Local.TwoCarrierTypedSupport.Objects
import Papers.WP.Proof.Local.PhysicalPairCut.Summation

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical Pointwise ENNReal
namespace WP.V5.Stage1.PairTypedSupport
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry WP.External.ShortSupportingPieceGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.SupportConjugation
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.OriginalMarkedCut
open WP.V5.CarrierRootedCut WP.V5.CarrierCut WP.V5.CutSupport WP.V5.BoundedCodes WP.V5.ActualSupportFunctor
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge WP.Geometry.HyperbolicCusps
variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ)
  (l : SL2Lift (sourceDeck B.surface))
local instance typedByCutDiscrete : DiscreteTopology l.group:=source_lift_discrete B.surface l
local instance typedByCutFree : IsCancelSMul l.group ℍ:=source_lift_free B.surface l
variable {n r : ℕ} (beta : Fin n≃ParabolicCuspClass l.group)
  (kappa : Fin r→Classes.Primitive l.group) (hi : Function.Injective kappa)
  (hs : ∀i,InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group (kappa i)).axis)
    (Ico 0 (Classes.length l.group (kappa i))))
  (hd : ∀i j,i≠j→Disjoint (Classes.trace l.group (kappa i)) (Classes.trace l.group (kappa j)))


open WP.V5.Stage1.PhysicalPairCut WP.V5.Stage1.PairTypedChild


variable (h:DeckRegularity B.surface)(M k1 k2:ℕ)(typeGenus typeCusps:Fin 2→ℕ)
 (P Q:SupportingPieceClassics B hc)(R S:ℝ)(j k:ℕ)
 (f:(Fin j→PSL2)→ℝ≥0∞)(q:(Fin k→PSL2)→ℝ≥0∞)

/-- The genuine original nonzero-support bijection respects the actual
fixed-type predicate on the SAME component images. All zero values and
arbitrary NN sizes are retained; no type recognition is assumed as a field. -/
theorem actual_typed_cut_pair_sum_eq_original_physical (hf:Measurable f)(hq:Measurable q):
    (∑'roots:OrderedRoots B hc l beta kappa hi hs hd M,
      if Condition (cutData B hc l kappa hi hs hd beta) M k1 k2 typeGenus typeCusps roots.val then
        rootProduct B hc l beta kappa hi hs hd h M R S j k f q roots else 0)=
    ∑'Y:CarrierImage B hc P,∑'Z:CarrierImage B hc Q,
      if TypedPhysicalPairInCut B hc l beta kappa hi hs hd M k1 k2 typeGenus typeCusps P Q (Y,Z) then
        physicalProduct B hc h P Q R S j k f q (Y,Z) else 0:=by
  let u:=rootProduct B hc l beta kappa hi hs hd h M R S j k f q
  let v:=physicalProductInCut B hc l beta kappa hi hs hd h M P Q R S j k f q
  let e:=activeRootCarrierEquiv B hc l beta kappa hi hs hd h M P Q R S j k f q hf hq
  have he(x:Function.support u):u x.val=v (e x).val:=
    (activeRootCarrierMap_spec B hc l beta kappa hi hs hd h M P Q R S j k f q hf hq x).2.symm
  have ht(x:Function.support u):
      Condition (cutData B hc l kappa hi hs hd beta) M k1 k2 typeGenus typeCusps x.val.val↔
      TypedPhysicalPairInCut B hc l beta kappa hi hs hd M k1 k2 typeGenus typeCusps P Q (e x).val:=by
    have hImages:= (activeRootCarrierMap_spec B hc l beta kappa hi hs hd h M P Q R S j k f q hf hq x).1
    constructor
    · intro hType
      exact ⟨x.val,hImages,hType⟩
    · rintro ⟨roots,hRoots,hType⟩
      have hr:roots=x.val:=ordered_roots_unique B hc l beta kappa hi hs hd M P Q (e x).val
        roots x.val hRoots hImages
      simpa only [hr] using hType
  have heq:=filtered_support_equiv_tsum u v e he
    (fun roots=>Condition (cutData B hc l kappa hi hs hd beta) M k1 k2 typeGenus typeCusps roots.val)
    (TypedPhysicalPairInCut B hc l beta kappa hi hs hd M k1 k2 typeGenus typeCusps P Q) ht
  refine heq.trans ?_
  calc
    (∑'YZ:CarrierImage B hc P×CarrierImage B hc Q,
      if TypedPhysicalPairInCut B hc l beta kappa hi hs hd M k1 k2 typeGenus typeCusps P Q YZ then v YZ else 0)=
      ∑'YZ:CarrierImage B hc P×CarrierImage B hc Q,
      if TypedPhysicalPairInCut B hc l beta kappa hi hs hd M k1 k2 typeGenus typeCusps P Q YZ then
        physicalProduct B hc h P Q R S j k f q YZ else 0:=by
      apply tsum_congr
      intro YZ
      by_cases hType:TypedPhysicalPairInCut B hc l beta kappa hi hs hd M k1 k2 typeGenus typeCusps P Q YZ
      · rw [ite_eq_left hType,ite_eq_left hType]
        exact ite_eq_left (typed_physical_pair_in_cut B hc l beta kappa hi hs hd M k1 k2 typeGenus typeCusps P Q YZ hType)
      · rw [ite_eq_right hType,ite_eq_right hType]
    _=_:=ENNReal.tsum_prod'

end WP.V5.Stage1.PairTypedSupport
