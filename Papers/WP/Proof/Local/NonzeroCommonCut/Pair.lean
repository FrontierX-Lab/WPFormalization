import Papers.WP.Proof.Local.NonzeroCommonCut.Child

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical Pointwise ENNReal
namespace WP.V5.Stage1.NonzeroCommonCut
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry WP.External.ShortSupportingPieceGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.SupportConjugation
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.OriginalMarkedCut
open WP.V5.CarrierRootedCut WP.V5.CarrierCut WP.V5.CutSupport WP.V5.BoundedCodes WP.V5.ActualSupportFunctor
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge WP.Geometry.HyperbolicCusps
variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ) (h : DeckRegularity B.surface)
  (l : SL2Lift (sourceDeck B.surface))
local instance : DiscreteTopology l.group:=source_lift_discrete B.surface l
local instance : IsCancelSMul l.group ℍ:=source_lift_free B.surface l
variable {n r : ℕ} (beta : Fin n≃ParabolicCuspClass l.group)
  (kappa : Fin r→Classes.Primitive l.group) (hi : Function.Injective kappa)
  (hs : ∀i,InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group (kappa i)).axis)
    (Ico 0 (Classes.length l.group (kappa i))))
  (hd : ∀i j,i≠j→Disjoint (Classes.trace l.group (kappa i)) (Classes.trace l.group (kappa j)))

/-- Distinct original cut children have disjoint actual source images,
using the true component-index dictionary, not an arbitrary carrier model. -/
theorem distinct_actual_child_images_disjoint
    (c d : Fin (cutData B hc l kappa hi hs hd beta).components) (hcd : c≠d) :
    Disjoint ((pieceAt B hc l kappa hi hs hd beta c).point ''
      intrinsicInterior (pieceAt B hc l kappa hi hs hd beta c).model)
      ((pieceAt B hc l kappa hi hs hd beta d).point ''
        intrinsicInterior (pieceAt B hc l kappa hi hs hd beta d).model):=by
  rw [pieceAt_image,pieceAt_image]
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨hxc,hc0⟩:=hx
  obtain ⟨hxd,hd0⟩:=hy
  exact hcd (hc0.symm.trans hd0)

/-- Nonzero TWO-child product, with independent tests/windows/orders,
produces TWO original disjoint physical carriers and the exact original
physical product. Neither child needs all-edge-star; zero terms are handled
by the caller rather than replaced by an assumed active-carrier field. -/
theorem nonzero_child_pair_original_physical
    (SP SQ : SupportingPieceClassics B hc)
    (c d : Fin (cutData B hc l kappa hi hs hd beta).components) (hcd : c≠d)
    (R S : ℝ) (j k : ℕ) (f : (Fin j→PSL2)→ℝ≥0∞) (q : (Fin k→PSL2)→ℝ≥0∞)
    (hf : Measurable f) (hq : Measurable q)
    (hn : actualFibre R j f (actualComponentCoreGroup B hc h l kappa hi hs hd beta c)*
      actualFibre S k q (actualComponentCoreGroup B hc h l kappa hi hs hd beta d)≠0) :
    ∃(Y : CarrierImage B hc SP) (Z : CarrierImage B hc SQ),Disjoint Y.val Z.val ∧
      Y.val=(pieceAt B hc l kappa hi hs hd beta c).point ''
        intrinsicInterior (pieceAt B hc l kappa hi hs hd beta c).model ∧
      Z.val=(pieceAt B hc l kappa hi hs hd beta d).point ''
        intrinsicInterior (pieceAt B hc l kappa hi hs hd beta d).model ∧
      physicalCarrierFibre B hc h SP R j f Y*physicalCarrierFibre B hc h SQ S k q Z=
        actualFibre R j f (actualComponentCoreGroup B hc h l kappa hi hs hd beta c)*
          actualFibre S k q (actualComponentCoreGroup B hc h l kappa hi hs hd beta d):=by
  have hc0 : actualFibre R j f (actualComponentCoreGroup B hc h l kappa hi hs hd beta c)≠0:=by
    intro hz
    exact hn (by rw [hz,zero_mul])
  have hd0 : actualFibre S k q (actualComponentCoreGroup B hc h l kappa hi hs hd beta d)≠0:=by
    intro hz
    exact hn (by rw [hz,mul_zero])
  obtain ⟨Y,hY,hfY,_hNY⟩:=nonzero_actual_child_original_physical B hc h l beta kappa hi hs hd SP c R j f hf hc0
  obtain ⟨Z,hZ,hqZ,_hNZ⟩:=nonzero_actual_child_original_physical B hc h l beta kappa hi hs hd SQ d S k q hq hd0
  refine ⟨Y,Z,?_,hY,hZ,?_⟩
  · rw [hY,hZ]
    exact distinct_actual_child_images_disjoint B hc l beta kappa hi hs hd c d hcd
  · exact congrArg₂ (fun x y : ℝ≥0∞=>x*y) hfY hqZ

end WP.V5.Stage1.NonzeroCommonCut
