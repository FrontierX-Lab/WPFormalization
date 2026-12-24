import Papers.WP.Proof.Local.GenuineCutModuli.ActualChamberDeckPlacement

/-! Any equivariant marked model of this chamber realizes its actual glued image. -/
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

include hi hs hd hp in
theorem marked_chamber_realization (hc : B.surface.domain = univ) (v : Vertex Γ (b))
    {Δ : Subgroup SL(2, ℝ)} (e : Δ ≃* componentStabilizer Γ (b) v)
    (F : ℍ ≃ₜ ℍ) (hF : ∀ (a : Δ) (x : ℍ), F (a • x) = ((e a).val : PSL2) • F x) :
    realizesChamber B.surface (D v) Δ := by
  let A := (IsometryEquiv.constSMul q : ℍ ≃ᵢ ℍ).toHomeomorph
  let W := U ∩ componentRegion Γ (b) v
  refine ⟨F.trans A,A '' W,A.isOpenMap _ (isOpen_interior.inter (componentRegion_isOpen _ _ _)),
    (actual_chamber_core_connected ρ C β hi hs hd v).image A A.continuous.continuousOn,
    image_image _ _ _,?_,?_⟩
  · intro a
    let g := (e a).val
    obtain ⟨d,hd'⟩ := placed_core_action ρ Q C q hp hc g
    refine ⟨d,?_,?_⟩
    · rintro _ ⟨x,hx,rfl⟩
      change d.val (q • x) ∈ _
      rw [← hd']
      apply mem_image_of_mem A
      have h₁ : (fun z : ℍ => (g : PSL2) • z) '' U = U := by
        let G := (IsometryEquiv.constSMul (g : PSL2) : ℍ ≃ᵢ ℍ).toHomeomorph
        exact (G.image_interior _).trans (congrArg interior (coreDomain_smul Γ g))
      have h₂ := (mem_componentStabilizer_iff_region Γ (b) v g).mp (e a).property
      exact ⟨h₁ ▸ mem_image_of_mem _ hx.1,h₂ ▸ mem_image_of_mem _ hx.2⟩
    · intro x
      change q • F (a • x) = d.val (q • F x)
      rw [hF]
      exact hd' _
  · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ he
    obtain ⟨g,hg⟩ := placed_core_fiber ρ Q C q hp hx.1 hy.1 he
    have hgv := mem_componentStabilizer_of_point Γ (b) v g x hx.2 (hg.symm ▸ hy.2)
    obtain ⟨a,ha⟩ := e.surjective ⟨g,hgv⟩
    refine ⟨a,?_⟩
    change A (F (a • F.symm (A.symm (A x)))) = A y
    rw [A.symm_apply_apply,hF,F.apply_symm_apply,ha]
    exact congrArg A hg

end WP.V5.Local.BorderedSource
