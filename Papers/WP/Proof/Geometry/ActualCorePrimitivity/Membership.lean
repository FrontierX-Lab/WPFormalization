import Papers.WP.Proof.Geometry.ActualCorePrimitivity.AxisOverlap
import Papers.WP.Proof.Geometry.ActualCarrierInterior.Shift
import Papers.WP.Proof.Geometry.ActualCorePrimitivity.InteriorOverlap
import Papers.WP.Proof.Geometry.BoundaryOutsidePingPong

noncomputable section
universe u v
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.BoundaryPrimitive
open Set WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.V5.Local WP.V5.Local.Joint WP.Geometry.HyperbolicModel PrimitiveAxisBridge
open Axial ConvexDomain

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
  (l : SL2Lift (sourceDeck B.surface)) (s : Finset B.curves.Primitive) (z : ℍ)
  (hz : B.surface.project z ∈ carrier B s)
local instance : IsCancelSMul l.group ℍ := CoherentLift.source_lift_free B.surface l

/-- An actual ambient deck transformation preserving a genuine boundary wall
of the true monodromy core belongs to the true monodromy subgroup. The
overlap needed for this conclusion is proved by convex separation. -/
theorem deck_mem_of_core_wall_preservation
    (o : ℍ) (ho : o ∈ interior (CoreCover.coreDomain (CarrierHull.carrierPSLGroup B hc l s z hz)))
    (i : BoundaryWall (CoreCover.coreDomain (CarrierHull.carrierPSLGroup B hc l s z hz)))
    (a : l.group) (hpres : ∀ x ∈ i.val, a • x ∈ i.val) :
    a ∈ CarrierMonodromy.carrierDeckGroup B.surface hc l (carrier B s) z hz := by
  let C := CoreCover.coreDomain (CarrierHull.carrierPSLGroup B hc l s z hz)
  let P := wallFrame C o ho i
  have hP : range (conjugateAxis P) = i.val := (wallFrame_spec C o ho i).1
  have hAxis : range (conjugateAxis P) ⊆ C := by
    rw [hP]
    exact i.property.choose_spec.2.trans (CoreCover.coreDomain_closed _).frontier_subset
  let M : SL(2, ℝ) := P⁻¹ * a * P
  have ht : 2 ≤ |Matrix.trace M.val| := by
    have he := trace_conjugate (a : SL(2, ℝ)) P⁻¹
    simp only [inv_inv] at he
    change 2 ≤ |Matrix.trace (P⁻¹ * (a : SL(2, ℝ)) * P).val|
    rw [he]
    exact FreeLoops.abs_trace_ge_two l.group a
  have hzero : ∀ t : ℝ, (M • axis t).re = 0 := by
    intro t
    have hh := hpres (conjugateAxis P t) (hP ▸ mem_range_self t)
    rw [← hP] at hh
    obtain ⟨r, hr⟩ := hh
    have he : M • axis t = axis r := by
      simpa only [M, conjugateAxis, mul_smul, inv_smul_smul, Subgroup.smul_def] using
        (congrArg (fun x : ℍ => P⁻¹ • x) hr).symm
    rw [he, axis_re]
  obtain ⟨hb, hd⟩ := CarrierInterior.offDiagonal_zero_of_preserves_axis M ht hzero
  obtain ⟨x, hx, hax⟩ := framed_domain_interiors_overlap C (CoreCover.coreDomain_convex _)
    P hAxis o ho (wallFrame_spec C o ho i).2 a hb hd
  exact CorePrimitive.deck_mem_of_core_interior_overlap B hc l s z hz a x hx hax

end WP.V5.Stage1.BoundaryPrimitive
