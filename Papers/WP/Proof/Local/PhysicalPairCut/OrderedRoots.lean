import Papers.WP.Proof.Local.PhysicalPairCut.Images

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


/-- The literal original eligible ORDERED pair of true cut children. -/
abbrev OrderedRoots (M : ℕ) :=
  {roots : Fin 2→Fin (cutData B hc l kappa hi hs hd beta).components//
    PairCutCover.Eligible (cutData B hc l kappa hi hs hd beta) M roots}

/-- Physical carriers belong to this SAME cut precisely by their two
actual component images. This is a transparent association predicate, not
an assumed existence, bound, fibre value or measurable decoder. -/
def PhysicalPairInCut (M : ℕ) (P Q : SupportingPieceClassics B hc)
    (YZ : CarrierImage B hc P×CarrierImage B hc Q) : Prop:=
  ∃roots : OrderedRoots B hc l beta kappa hi hs hd M,
    YZ.1.val=childImage B hc l beta kappa hi hs hd (roots.val 0) ∧
      YZ.2.val=childImage B hc l beta kappa hi hs hd (roots.val 1)

/-- A fixed original physical ordered pair can occur at MOST ONCE among
the eligible roots of one true cut. No isomorphism multiplicity is divided out. -/
theorem ordered_roots_unique (M : ℕ) (P Q : SupportingPieceClassics B hc)
    (YZ : CarrierImage B hc P×CarrierImage B hc Q)
    (a b : OrderedRoots B hc l beta kappa hi hs hd M)
    (ha : YZ.1.val=childImage B hc l beta kappa hi hs hd (a.val 0) ∧
      YZ.2.val=childImage B hc l beta kappa hi hs hd (a.val 1))
    (hb : YZ.1.val=childImage B hc l beta kappa hi hs hd (b.val 0) ∧
      YZ.2.val=childImage B hc l beta kappa hi hs hd (b.val 1)) : a=b:=by
  apply Subtype.ext
  funext i
  fin_cases i
  · exact childImage_injective B hc l beta kappa hi hs hd (ha.1.symm.trans hb.1)
  · exact childImage_injective B hc l beta kappa hi hs hd (ha.2.symm.trans hb.2)

/-- The actual association already forces the two ORIGINAL carriers to
have disjoint interiors; identical carriers are never inserted in this ring. -/
theorem physicalPairInCut_disjoint (M : ℕ) (P Q : SupportingPieceClassics B hc)
    (YZ : CarrierImage B hc P×CarrierImage B hc Q)
    (hp : PhysicalPairInCut B hc l beta kappa hi hs hd M P Q YZ) :
    Disjoint YZ.1.val YZ.2.val:=by
  obtain ⟨roots,hY,hZ⟩:=hp
  rw [hY,hZ]
  exact NonzeroCommonCut.distinct_actual_child_images_disjoint B hc l beta kappa hi hs hd
    (roots.val 0) (roots.val 1) (fun he=>by
      have hh: (0 : Fin 2)=1:=roots.property.1 he
      exact (by decide : (0 : Fin 2)≠1) hh)

end WP.V5.Stage1.PhysicalPairCut
