import Papers.WP.Proof.Local.GenuineCutModuli.ActualWPCutPieceEuler

/-! The full marked deck action projects on the original complete surface. -/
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

local notation "Γ" => BorderedWP.markedImage ρ
local notation "U" => interior (coreDomain (Deck Γ))
local notation "b" => fun i => C.markedAxisEquiv.symm (Q.model.curves.representative (β i))
local notation "p" => fun x : ℍ => B.surface.project (q • x)
local notation "D" => gluedChamberImage ρ Q C β q

variable
    (hp : ∀ (x : ℍ) (hx : x ∈ coreDomain (BorderedWP.markedImage ρ).val.group),
      Q.point (C.point ⟨projection (BorderedWP.markedImage ρ) x, ⟨x, hx, rfl⟩⟩) =
        B.surface.project (q • x))

open WP.V5.Stage1.LiteralCutTransplant

include hp

theorem placed_core_action (hc : B.surface.domain = univ) (g : Deck Γ) :
    ∃ d : B.surface.Γ, ∀ x : ℍ, q • ((g : PSL2) • x) = d.val (q • x) := by
  let z := C.coordinate
  let a := q * z⁻¹
  have hu : (interior Q.model.surface.domain).Nonempty := by
    obtain ⟨x,hx⟩ := ρ.property.core_interior_nonempty
    refine ⟨z • x,?_⟩
    rw [C.domain_eq]
    let F := (IsometryEquiv.constSMul z : ℍ ≃ᵢ ℍ).toHomeomorph
    exact (F.image_interior _).subset (mem_image_of_mem F hx)
  have he : ∀ w ∈ Q.model.surface.domain, Q.point (Q.model.surface.project w) =
      B.surface.project (a • w) := by
    intro w hw
    rw [C.domain_eq] at hw
    obtain ⟨x,hx,rfl⟩ := hw
    rw [← C.point_projection x hx]
    simpa only [a,z,mul_smul,inv_smul_smul] using hp x hx
  let g₀ : Q.model.surface.Γ :=
    ⟨pslToIsometryHom (z * g.val * z⁻¹),by
      rw [C.group_eq]
      exact Subgroup.mem_map.mpr ⟨_,Subgroup.mem_map.mpr ⟨g.val,g.property,rfl⟩,rfl⟩⟩
  refine ⟨⟨_,placed_deck_mem hc Q a hu he g₀⟩,?_⟩
  intro x
  change _ = a • ((z * g.val * z⁻¹) • (a⁻¹ • (q • x)))
  simp only [a,mul_inv_rev,inv_inv,mul_smul,inv_smul_smul]

theorem placed_core_fiber {x y : ℍ} (hx : x ∈ U) (hy : y ∈ U)
    (he : B.surface.project (q • x) = B.surface.project (q • y)) :
    ∃ g : Deck Γ, (g : PSL2) • x = y := by
  have hx' := (coordinate_interior_iff C (interior_subset hx)).mpr hx
  have hy' := (coordinate_interior_iff C (interior_subset hy)).mpr hy
  have h := Q.interior_injective hx' hy'
    ((hp x (interior_subset hx)).trans (he.trans (hp y (interior_subset hy)).symm))
  exact (projection_eq_iff Γ x y).mp (congrArg Subtype.val (C.point.injective h))

end WP.V5.Local.BorderedSource
