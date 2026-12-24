import Papers.WP.Proof.Geometry.IntrinsicUniverseLift.Boundary
import Papers.WP.Proof.Geometry.ActualCompleteBorderedGeometry
import Papers.WP.Proof.External.ShortIntrinsicBoundaryGeometry

noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u v
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.IntrinsicULift
open Set
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Joint
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge

variable (B : BorderedGeometry.{u, v}) (hc : B.surface.domain = univ)
  (l : SL2Lift (sourceDeck B.surface))

local instance : DiscreteTopology l.group :=
  WP.V5.Stage1.CoherentLift.source_lift_discrete B.surface l
local instance : IsCancelSMul l.group ℍ :=
  WP.V5.Stage1.CoherentLift.source_lift_free B.surface l

local notation "SLB" => CompleteFiniteType.completeBorderedGeometry l.group
  (WP.V5.Stage1.CoherentLift.source_lift_finite_area B.surface hc l)
local notation "E" => WP.V5.Stage1.CoherentLift.sourceIsometry B.surface hc l
local notation "e" => WP.V5.Stage1.CoherentLift.primitiveEquiv B.surface hc B.curves l

theorem sourcePoint_image (P : IntrinsicPiece SLB) :
    (fun p : ULift.{u} P.model.surface.Point => (E) (P.point p.down)) ''
      intrinsicInterior (liftBordered.{u, v} P.model) =
      (E) '' (P.point '' intrinsicInterior P.model) := by
  calc
    _ = (fun p : P.model.surface.Point => (E) (P.point p)) '' intrinsicInterior P.model :=
      liftedPoint_image P.model (fun p => (E) (P.point p))
    _ = _ := Set.image_comp (fun q : (SLB).surface.Point => (E) q) P.point _

/-- Uplift the CONSTRUCTED Type0 intrinsic model/double/boundary and then use
the proved SAME-source ambient/class equivalences. No arbitrary high-universe
data is shrunk, and the original ambient universes are unchanged. -/
def sourcePiece (P : IntrinsicPiece SLB) : IntrinsicPiece B where
  model := liftBordered P.model
  boundary := liftBoundary P.boundary
  double := liftDouble P.double
  point p := (E) (P.point p.down)
  local_isometry p := by
    obtain ⟨r, hr, hi⟩ := P.local_isometry p.down
    refine ⟨r, hr, ?_⟩
    intro x hx y hy
    exact ((E).isometry.dist_eq (P.point x.down) (P.point y.down)).trans
      (hi x.down hx y.down hy)
  interior_injective x hx y hy he := by
    apply ULift.ext
    apply P.interior_injective
    · exact (mem_liftInterior P.model x.down).mp hx
    · exact (mem_liftInterior P.model y.down).mp hy
    · exact (E).injective he
  image_open := by
    have hopen : IsOpen ((E) '' (P.point '' intrinsicInterior P.model)) :=
      (E).toHomeomorph.isOpenMap _ P.image_open
    exact Eq.mpr (congrArg IsOpen (sourcePoint_image B hc l P)) hopen
  image_connected := by
    have hconn : IsPreconnected ((E) '' (P.point '' intrinsicInterior P.model)) :=
      P.image_connected.image _ (E).continuous.continuousOn
    exact Eq.mpr (congrArg IsPreconnected (sourcePoint_image B hc l P)) hconn
  primitiveProjection γ := (e).symm (P.primitiveProjection γ.down)
  length_preserved γ := by
    rw [IntrinsicTransport.primitiveEquiv_inverse_length]
    exact P.length_preserved γ.down
  axis_map γ := by
    obtain ⟨p, r, hP⟩ := P.axis_map γ.down
    obtain ⟨q, s, hQ⟩ := IntrinsicTransport.primitiveEquiv_inverse_axis_map
      B.surface hc B.curves l (P.primitiveProjection γ.down)
    obtain ⟨a, b, hab⟩ := IntrinsicTransport.affine_phase_compose p q r s
    refine ⟨a, b, fun t => ?_⟩
    change (E) (P.point (curveParam P.model γ.down t)) = _
    rw [hP]
    change (E) (OrbitSurface.projection l.group
      ((Classes.representative l.group (P.primitiveProjection γ.down)).axis
        (if r then p - t else p + t))) = _
    rw [hQ]
    exact congrArg (fun t => curveParam B ((e).symm (P.primitiveProjection γ.down)) t) (hab t)
  boundary_simple j := by
    have h := WP.V5.Stage1.PrimitiveTransport.primitiveEquiv_simpleTrace_iff B hc l
      ((e).symm (P.primitiveProjection (P.boundary.curve j)))
    apply h.mpr
    have hs := P.boundary_simple j
    change Set.InjOn (OrbitSurface.projection l.group ∘
      (Classes.representative l.group (P.primitiveProjection (P.boundary.curve j))).axis)
      (Ico 0 (Classes.length l.group (P.primitiveProjection (P.boundary.curve j)))) at hs
    simpa only [Equiv.apply_symm_apply] using hs
  lift_interior γ hγ := by
    have hsub : (SLB).curves.trace ((e) γ) ⊆ P.point '' intrinsicInterior P.model := by
      intro x hx
      have hEx : (E) x ∈ B.curves.trace γ := by
        rw [← WP.V5.Stage1.CoherentLift.primitiveEquiv_trace B.surface hc B.curves l γ]
        exact ⟨x, hx, rfl⟩
      obtain ⟨p, hp, he⟩ := hγ hEx
      exact ⟨p.down, (mem_liftInterior P.model p.down).mp hp, (E).injective he⟩
    obtain ⟨β, hβ⟩ := P.lift_interior ((e) γ) hsub
    refine ⟨ULift.up β, ?_⟩
    change (e).symm (P.primitiveProjection β) = γ
    rw [hβ, Equiv.symm_apply_apply]

theorem sourcePiece_model (P : IntrinsicPiece SLB) :
    (sourcePiece B hc l P).model = liftBordered.{u, v} P.model := rfl

theorem sourcePiece_model_group (P : IntrinsicPiece SLB) :
    (sourcePiece B hc l P).model.surface.Γ = P.model.surface.Γ := rfl

theorem sourcePiece_model_domain (P : IntrinsicPiece SLB) :
    (sourcePiece B hc l P).model.surface.domain = P.model.surface.domain := rfl

theorem sourcePiece_model_projection (P : IntrinsicPiece SLB) (z : ℍ) :
    (sourcePiece B hc l P).model.surface.project z = ULift.up (P.model.surface.project z) := rfl

theorem sourcePiece_model_area_image (P : IntrinsicPiece SLB) (s : Set P.model.surface.Point) :
    (sourcePiece B hc l P).model.surface.area (ULift.up '' s) = P.model.surface.area s :=
  liftSurface_area_image P.model.surface s

theorem sourcePiece_point_up (P : IntrinsicPiece SLB) (p : P.model.surface.Point) :
    (sourcePiece B hc l P).point (ULift.up p) = (E) (P.point p) := rfl

theorem sourcePiece_primitive_up (P : IntrinsicPiece SLB) (γ : P.model.curves.Primitive) :
    (sourcePiece B hc l P).primitiveProjection (ULift.up γ) =
      (e).symm (P.primitiveProjection γ) := rfl

theorem sourcePiece_boundary_label (P : IntrinsicPiece SLB) (j : Fin P.model.boundaries) :
    (sourcePiece B hc l P).boundary.curve j = ULift.up (P.boundary.curve j) := rfl

theorem sourcePiece_image (P : IntrinsicPiece SLB) :
    (sourcePiece B hc l P).point '' intrinsicInterior (sourcePiece B hc l P).model =
      (E) '' (P.point '' intrinsicInterior P.model) := by
  exact sourcePoint_image B hc l P

end WP.V5.Stage1.IntrinsicULift
