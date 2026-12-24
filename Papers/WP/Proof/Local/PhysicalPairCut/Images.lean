import Papers.WP.Proof.Local.GlobalPairWindows.Normalized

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


/-- The actual source image of a literal component of the SAME true cut. -/
abbrev childImage (c : Fin (cutData B hc l kappa hi hs hd beta).components) :=
  (pieceAt B hc l kappa hi hs hd beta c).point ''
    intrinsicInterior (pieceAt B hc l kappa hi hs hd beta c).model

/-- Every actual cut component has a genuine point in its source image. -/
theorem childImage_nonempty (c : Fin (cutData B hc l kappa hi hs hd beta).components) :
    (childImage B hc l beta kappa hi hs hd c).Nonempty:=by
  obtain ⟨p,hp⟩:=ConnectedComponents.surjective_coe
    ((sourceComponentIndex B hc l kappa hi hs hd beta).symm c)
  refine ⟨p.val,?_⟩
  rw [childImage,pieceAt_image]
  exact ⟨p.property,by rw [hp,Equiv.apply_symm_apply]⟩

/-- Whole source component images, rather than chosen model labels,
uniquely determine the original child index. -/
theorem childImage_injective : Function.Injective (childImage B hc l beta kappa hi hs hd):=by
  intro c d he
  obtain ⟨p,hp⟩:=childImage_nonempty B hc l beta kappa hi hs hd c
  have hq:=he ▸ hp
  rw [childImage,pieceAt_image] at hp hq
  obtain ⟨hc0,hpc⟩:=hp
  obtain ⟨hd0,hpd⟩:=hq
  exact hpc.symm.trans hpd

end WP.V5.Stage1.PhysicalPairCut
