import Papers.WP.Proof.Local.FullWordCut.AxisSets
import Papers.WP.Proof.Local.GenuineCutModuli.ActualFixedPeripheralAxisContact

/-! Unoriented deck equality identifies the full projected geodesic. -/
noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false


open Set Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.BorderedSource

open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.BasedCarrier
open WP.V5.Local.CutTree WP.V5.Local.CoreMarking
open WP.V5.Local.WPSource

universe u v w
open WP.V5.Local.CoreCover WP.V5.GenuineChildCut
open WP.V5.Local.Statements

open WP.Critical.PantsCluster
open WP.V5.Stage1.IntrinsicCompletion
variable {B : BorderedGeometry.{u, v}} {R : CofiniteSurfaceGroup} {n r : ℕ}
    {P : PeripheralSystem R.val n} {L : Fin n → ℝ} (ρ : BorderedWP.MarkedRepresentation P L)
    (Q : IntrinsicPiece B)
    (C : CoreCoordinateRealization Q.model.surface (BorderedWP.markedImage ρ))
    (β : Fin r → Q.model.curves.Primitive)
    (hi : ∀ i, Q.model.curves.trace (β i) ⊆ intrinsicInterior Q.model)
    (hs : ∀ i, SimpleTrace Q.model (β i))
    (hd : Pairwise (fun i j => Disjoint (Q.model.curves.trace (β i)) (Q.model.curves.trace (β j))))
    (q : PSL2)

open WP.V5.Local.FullWordCut

theorem placed_peripheral_trace (hc : B.surface.domain = univ)
    (γ : B.curves.Primitive) (g : PSL2)
    (h : SameBoundaryDeckClass B.surface (B.curves.representative γ).deck.val (q * g * q⁻¹)) :
    B.curves.trace γ = (fun x : ℍ => B.surface.project (q • x)) '' axisSet g := by
  let Y := B.curves.representative γ
  obtain ⟨d,hd⟩ := h
  have hx (x : ℍ) : x ∈ B.surface.domain := by rw [hc];trivial
  have hdir (a : PSL2) (ha : Y.deck.val = d.val * pslToIsometryHom a * d.val⁻¹) :
      B.curves.trace γ = B.surface.project '' axisSet a := by
    let F := fun t : ℝ => d.val.symm (Y.axis t)
    have ht (t : ℝ) : a • F t = F (t + Y.period) := by
      apply d.val.injective
      rw [show F (t + Y.period) = d.val.symm (Y.axis (t + Y.period)) from rfl,
        IsometryEquiv.apply_symm_apply,← Y.translates,ha]
      rfl
    rw [axisSet_eq_range a F (d.val.symm.isometry.comp Y.isometry) _ Y.period_pos ht]
    change B.surface.project '' range Y.axis = _
    rw [← range_comp,← range_comp]
    apply congrArg Set.range
    funext t
    exact (B.surface.fibers _ (hx _) _ (hx _)).mpr
      ⟨d⁻¹,rfl⟩
  have hh : B.curves.trace γ = B.surface.project '' axisSet (q * g * q⁻¹) := by
    rcases hd with hd | hd
    · exact hdir _ hd
    · rw [← axisSet_inv]
      exact hdir _ hd
  rw [hh,axisSet_conjugate,image_image]

end WP.V5.Local.BorderedSource
