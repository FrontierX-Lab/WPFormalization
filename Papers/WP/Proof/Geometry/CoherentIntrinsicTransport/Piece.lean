import Papers.WP.Proof.Geometry.CoherentIntrinsicTransport.SourceAxis
import Papers.WP.Proof.Geometry.ActualCompleteBorderedGeometry
import Papers.WP.Proof.External.ShortIntrinsicBoundaryGeometry

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.IntrinsicTransport
open Set
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Joint
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge

variable (B : BorderedGeometry.{0, 0}) (hc : B.surface.domain = univ)
  (l : SL2Lift (sourceDeck B.surface))

local instance sourceLiftDiscrete : DiscreteTopology l.group :=
  WP.V5.Stage1.CoherentLift.source_lift_discrete B.surface l
local instance sourceLiftFree : IsCancelSMul l.group ℍ :=
  WP.V5.Stage1.CoherentLift.source_lift_free B.surface l

local notation "SLB" => CompleteFiniteType.completeBorderedGeometry l.group
  (WP.V5.Stage1.CoherentLift.source_lift_finite_area B.surface hc l)
local notation "E" => WP.V5.Stage1.CoherentLift.sourceIsometry B.surface hc l
local notation "e" => WP.V5.Stage1.CoherentLift.primitiveEquiv B.surface hc B.curves l

/-- Transport an ACTUAL existing intrinsic piece through the same-source
ambient isometry and full primitive-class bijection. Its intrinsic model,
boundary catalogue and double are retained verbatim. No piece is assumed to
exist, and no orientation is inferred from its metric-only point map. -/
def sourcePiece (P : IntrinsicPiece SLB) : IntrinsicPiece B where
  model := P.model
  boundary := P.boundary
  double := P.double
  point := E ∘ P.point
  local_isometry p := by
    obtain ⟨r, hr, hi⟩ := P.local_isometry p
    refine ⟨r, hr, ?_⟩
    intro x hx y hy
    exact ((E).isometry.dist_eq (P.point x) (P.point y)).trans (hi x hx y hy)
  interior_injective x hx y hy he := P.interior_injective hx hy ((E).injective he)
  image_open := by
    rw [Set.image_comp]
    exact (E).toHomeomorph.isOpenMap _ P.image_open
  image_connected := by
    rw [Set.image_comp]
    exact P.image_connected.image _ (E).continuous.continuousOn
  primitiveProjection := (e).symm ∘ P.primitiveProjection
  length_preserved γ := by
    change B.curves.length ((e).symm (P.primitiveProjection γ)) = P.model.curves.length γ
    rw [primitiveEquiv_inverse_length]
    exact P.length_preserved γ
  axis_map γ := by
    obtain ⟨p, r, hP⟩ := P.axis_map γ
    obtain ⟨q, s, hQ⟩ := primitiveEquiv_inverse_axis_map B.surface hc B.curves l
      (P.primitiveProjection γ)
    obtain ⟨a, b, hab⟩ := affine_phase_compose p q r s
    refine ⟨a, b, fun t => ?_⟩
    change E (P.point (curveParam P.model γ t)) = _
    rw [hP]
    change E (OrbitSurface.projection l.group
      ((Classes.representative l.group (P.primitiveProjection γ)).axis
        (if r then p - t else p + t))) = _
    rw [hQ]
    exact congrArg (fun t => curveParam B ((e).symm (P.primitiveProjection γ)) t) (hab t)
  boundary_simple j := by
    have hs := WP.V5.Stage1.PrimitiveTransport.primitiveEquiv_simpleTrace_iff B hc l
      ((e).symm (P.primitiveProjection (P.boundary.curve j)))
    apply hs.mpr
    have hsimple := P.boundary_simple j
    change Set.InjOn (OrbitSurface.projection l.group ∘
      (Classes.representative l.group (P.primitiveProjection (P.boundary.curve j))).axis)
      (Ico 0 (Classes.length l.group (P.primitiveProjection (P.boundary.curve j)))) at hsimple
    simpa only [Equiv.apply_symm_apply] using hsimple
  lift_interior γ hγ := by
    have hsub : (SLB).curves.trace (e γ) ⊆ P.point '' intrinsicInterior P.model := by
      intro x hx
      have hEx : E x ∈ B.curves.trace γ := by
        rw [← WP.V5.Stage1.CoherentLift.primitiveEquiv_trace B.surface hc B.curves l γ]
        exact ⟨x, hx, rfl⟩
      obtain ⟨p, hp, he⟩ := hγ hEx
      exact ⟨p, hp, (E).injective he⟩
    obtain ⟨β, hβ⟩ := P.lift_interior (e γ) hsub
    refine ⟨β, ?_⟩
    change (e).symm (P.primitiveProjection β) = γ
    rw [hβ, Equiv.symm_apply_apply]

theorem sourcePiece_model (P : IntrinsicPiece SLB) :
    (sourcePiece B hc l P).model = P.model := rfl

theorem sourcePiece_boundary (P : IntrinsicPiece SLB) :
    (sourcePiece B hc l P).boundary = P.boundary := rfl

theorem sourcePiece_image (P : IntrinsicPiece SLB) :
    (sourcePiece B hc l P).point '' intrinsicInterior P.model =
      E '' (P.point '' intrinsicInterior P.model) := by
  change ((E) ∘ P.point) '' intrinsicInterior P.model = _
  exact Set.image_comp _ _ _

theorem sourcePiece_primitiveProjection (P : IntrinsicPiece SLB)
    (γ : P.model.curves.Primitive) :
    (sourcePiece B hc l P).primitiveProjection γ = (e).symm (P.primitiveProjection γ) := rfl

end WP.V5.Stage1.IntrinsicTransport
