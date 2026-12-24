import Papers.WP.Proof.Local.PhysicalPairCut.OrderedRoots

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical Pointwise ENNReal
namespace WP.V5.Stage1.PhysicalPairCut
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry WP.External.ShortSupportingPieceGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.SupportConjugation
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.OriginalMarkedCut
open WP.V5.CarrierRootedCut WP.V5.CarrierCut WP.V5.CutSupport WP.V5.BoundedCodes WP.V5.ActualSupportFunctor
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge WP.Geometry.HyperbolicCusps
variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ)
  (l : SL2Lift (sourceDeck B.surface))
local instance : DiscreteTopology l.group:=source_lift_discrete B.surface l
local instance : IsCancelSMul l.group ℍ:=source_lift_free B.surface l
variable {n r : ℕ} (beta : Fin n≃ParabolicCuspClass l.group)
  (kappa : Fin r→Classes.Primitive l.group) (hi : Function.Injective kappa)
  (hs : ∀i,InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group (kappa i)).axis)
    (Ico 0 (Classes.length l.group (kappa i))))
  (hd : ∀i j,i≠j→Disjoint (Classes.trace l.group (kappa i)) (Classes.trace l.group (kappa j)))



variable (h : DeckRegularity B.surface) (M : ℕ) (P Q : SupportingPieceClassics B hc)
  (R S : ℝ) (j k : ℕ) (f : (Fin j→PSL2)→ℝ≥0∞) (q : (Fin k→PSL2)→ℝ≥0∞)


/-- The two original native NN fibre values of one actual ordered pair. -/
def rootProduct (a : OrderedRoots B hc l beta kappa hi hs hd M) : ℝ≥0∞:=
  actualFibre R j f (actualComponentCoreGroup B hc h l kappa hi hs hd beta (a.val 0))*
    actualFibre S k q (actualComponentCoreGroup B hc h l kappa hi hs hd beta (a.val 1))

/-- The two ORIGINAL ambient physical fibre values, with independent tests. -/
def physicalProduct (YZ : CarrierImage B hc P×CarrierImage B hc Q) : ℝ≥0∞:=
  physicalCarrierFibre B hc h P R j f YZ.1*physicalCarrierFibre B hc h Q S k q YZ.2

/-- Retain precisely the original physical pairs represented by this
literal actual cut/root predicate, and extend by zero elsewhere. -/
def physicalProductInCut (YZ : CarrierImage B hc P×CarrierImage B hc Q) : ℝ≥0∞:=
  if PhysicalPairInCut B hc l beta kappa hi hs hd M P Q YZ then
    physicalProduct B hc h P Q R S j k f q YZ else 0

/-- Same actual component images identify BOTH physical fibre values by
the proved source/reference-cut dictionary, not an assumed kernel equality. -/
theorem rootProduct_eq_physicalProduct
    (a : OrderedRoots B hc l beta kappa hi hs hd M)
    (YZ : CarrierImage B hc P×CarrierImage B hc Q)
    (ha : YZ.1.val=childImage B hc l beta kappa hi hs hd (a.val 0) ∧
      YZ.2.val=childImage B hc l beta kappa hi hs hd (a.val 1))
    (hf : Measurable f) (hq : Measurable q) :
    rootProduct B hc l beta kappa hi hs hd h M R S j k f q a=
      physicalProduct B hc h P Q R S j k f q YZ:=by
  exact congrArg₂ (fun x y : ℝ≥0∞=>x*y)
    (CommonCutFibres.actual_child_fibre_eq_original_physical B hc h l beta kappa hi hs hd
      P YZ.1 (a.val 0) ha.1 R j f hf)
    (CommonCutFibres.actual_child_fibre_eq_original_physical B hc h l beta kappa hi hs hd
      Q YZ.2 (a.val 1) ha.2 S k q hq)

/-- Every NONZERO eligible actual pair has original physical carriers,
with exact images and NN value. No active-carrier existence field occurs. -/
theorem nonzero_root_has_original_pair
    (a : OrderedRoots B hc l beta kappa hi hs hd M)
    (hf : Measurable f) (hq : Measurable q)
    (ha : rootProduct B hc l beta kappa hi hs hd h M R S j k f q a≠0) :
    ∃YZ : CarrierImage B hc P×CarrierImage B hc Q,
      (YZ.1.val=childImage B hc l beta kappa hi hs hd (a.val 0) ∧
        YZ.2.val=childImage B hc l beta kappa hi hs hd (a.val 1)) ∧
      physicalProduct B hc h P Q R S j k f q YZ=
        rootProduct B hc l beta kappa hi hs hd h M R S j k f q a:=by
  obtain ⟨Y,Z,_hDisj,hY,hZ,hVal⟩:=NonzeroCommonCut.nonzero_child_pair_original_physical
    B hc h l beta kappa hi hs hd P Q (a.val 0) (a.val 1)
    (fun he=>by
      have hh: (0 : Fin 2)=1:=a.property.1 he
      exact (by decide : (0 : Fin 2)≠1) hh) R S j k f q hf hq ha
  exact ⟨(Y,Z),⟨hY,hZ⟩,hVal⟩

/-- Actual NN nonzero support maps to original physical nonzero support. -/
def activeRootCarrierMap (hf : Measurable f) (hq : Measurable q) :
    Function.support (rootProduct B hc l beta kappa hi hs hd h M R S j k f q)→
      Function.support (physicalProductInCut B hc l beta kappa hi hs hd h M P Q R S j k f q):=by
  intro a
  let hp:=nonzero_root_has_original_pair B hc l beta kappa hi hs hd h M P Q R S j k f q
    a.val hf hq a.property
  let YZ:=Classical.choose hp
  have hs0:=Classical.choose_spec hp
  refine ⟨YZ,?_⟩
  have hCut : PhysicalPairInCut B hc l beta kappa hi hs hd M P Q YZ:=⟨a.val,hs0.1⟩
  change physicalProductInCut B hc l beta kappa hi hs hd h M P Q R S j k f q YZ≠0
  rw [physicalProductInCut,ite_eq_left hCut,hs0.2]
  exact a.property

/-- The chosen map is pinned by actual component images and value. The
choice itself supplies no additional geometric or probabilistic assertion. -/
theorem activeRootCarrierMap_spec (hf : Measurable f) (hq : Measurable q)
    (a : Function.support (rootProduct B hc l beta kappa hi hs hd h M R S j k f q)) :
    let YZ:= (activeRootCarrierMap B hc l beta kappa hi hs hd h M P Q R S j k f q hf hq a).val
    (YZ.1.val=childImage B hc l beta kappa hi hs hd (a.val.val 0) ∧
      YZ.2.val=childImage B hc l beta kappa hi hs hd (a.val.val 1)) ∧
    physicalProductInCut B hc l beta kappa hi hs hd h M P Q R S j k f q YZ=
      rootProduct B hc l beta kappa hi hs hd h M R S j k f q a.val:=by
  let hp:=nonzero_root_has_original_pair B hc l beta kappa hi hs hd h M P Q R S j k f q
    a.val hf hq a.property
  have hs0:=Classical.choose_spec hp
  refine ⟨hs0.1,?_⟩
  change physicalProductInCut B hc l beta kappa hi hs hd h M P Q R S j k f q
    (Classical.choose hp)=_
  rw [physicalProductInCut,ite_eq_left ⟨a.val,hs0.1⟩]
  exact hs0.2

/-- The true original-pair decoder is injective on nonzero actual roots. -/
theorem activeRootCarrierMap_injective (hf : Measurable f) (hq : Measurable q) :
    Function.Injective (activeRootCarrierMap B hc l beta kappa hi hs hd h M P Q R S j k f q hf hq):=by
  intro a b he
  have hA:= (activeRootCarrierMap_spec B hc l beta kappa hi hs hd h M P Q R S j k f q hf hq a).1
  have hB:= (activeRootCarrierMap_spec B hc l beta kappa hi hs hd h M P Q R S j k f q hf hq b).1
  have he0:=congrArg Subtype.val he
  apply Subtype.ext
  exact ordered_roots_unique B hc l beta kappa hi hs hd M P Q
    (activeRootCarrierMap B hc l beta kappa hi hs hd h M P Q R S j k f q hf hq a).val
    a.val b.val hA (he0 ▸ hB)

/-- Every original nonzero physical pair in the SAME cut comes from one
actual eligible root pair; fibre equality produces its nonzero native value. -/
theorem activeRootCarrierMap_surjective (hf : Measurable f) (hq : Measurable q) :
    Function.Surjective (activeRootCarrierMap B hc l beta kappa hi hs hd h M P Q R S j k f q hf hq):=by
  intro YZ
  have hCut : PhysicalPairInCut B hc l beta kappa hi hs hd M P Q YZ.val:=by
    by_contra hn
    have hz : physicalProductInCut B hc l beta kappa hi hs hd h M P Q R S j k f q YZ.val=0:=by
      rw [physicalProductInCut,ite_eq_right hn]
    exact YZ.property hz
  obtain ⟨a,hA⟩:=hCut
  have hv:=rootProduct_eq_physicalProduct B hc l beta kappa hi hs hd h M P Q R S j k f q
    a YZ.val hA hf hq
  have hn : rootProduct B hc l beta kappa hi hs hd h M R S j k f q a≠0:=by
    intro hz
    apply YZ.property
    rw [physicalProductInCut,ite_eq_left ⟨a,hA⟩,←hv,hz]
  let aa : Function.support (rootProduct B hc l beta kappa hi hs hd h M R S j k f q):=⟨a,hn⟩
  refine ⟨aa,?_⟩
  have hh:=(activeRootCarrierMap_spec B hc l beta kappa hi hs hd h M P Q R S j k f q hf hq aa).1
  apply Subtype.ext
  apply Prod.ext
  · exact Subtype.ext (hh.1.trans hA.1.symm)
  · exact Subtype.ext (hh.2.trans hA.2.symm)

end WP.V5.Stage1.PhysicalPairCut
