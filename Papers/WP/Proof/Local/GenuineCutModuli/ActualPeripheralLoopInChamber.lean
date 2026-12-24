import Papers.WP.Proof.Local.GenuineCutModuli.ActualWPOrderedEdgesAndCuffs

/-! Read a based loop in the actual placed component without selecting a cusp neighborhood. -/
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

/-- A connected lift in the specified region contains both ends of a deck translation. -/
def realizedDeckLoop (S : QuotientSurface.{u}) (M : Set S.Point) (g : DeckIsometry) : Prop :=
  ∃ K : Set ℍ, IsConnected K ∧ K ⊆ S.project ⁻¹' M ∧ ∃ x ∈ K, g x ∈ K

include hi hs hd in
theorem placed_marker_loop (j : Fin n) (v : Vertex Γ (b))
    (hv : componentAction Γ (b) (markedReferenceDeckEquiv ρ (P.generator j)) v = v) :
    realizedDeckLoop B.surface (D v) (pslToIsometryHom (q * ρ.val.hom (P.generator j) * q⁻¹)) := by
  let g := markedReferenceDeckEquiv ρ (P.generator j)
  let W := U ∩ componentRegion Γ (b) v
  have hW : IsConnected W := actual_chamber_core_connected ρ C β hi hs hd v
  obtain ⟨x,hx⟩ := hW.nonempty
  have h₁ : (fun z : ℍ => (g : PSL2) • z) '' U = U := by
    let F := (IsometryEquiv.constSMul (g : PSL2) : ℍ ≃ᵢ ℍ).toHomeomorph
    exact (F.image_interior _).trans (congrArg interior (coreDomain_smul Γ g))
  have h₂ := (mem_componentStabilizer_iff_region Γ (b) v g).mp
    ((mem_componentStabilizer_iff Γ (b) v g).mpr hv)
  have hfx : (g : PSL2) • x ∈ W :=
    ⟨h₁ ▸ mem_image_of_mem _ hx.1,h₂ ▸ mem_image_of_mem _ hx.2⟩
  refine ⟨(fun z : ℍ => q • z) '' W,hW.image _ (isometry_smul ℍ q).continuous.continuousOn,
    ?_,_,mem_image_of_mem _ hx,?_⟩
  · rintro _ ⟨y,hy,rfl⟩
    exact ⟨y,hy,rfl⟩
  · simp only [pslToIsometryHom_apply,mul_smul,inv_smul_smul]
    exact mem_image_of_mem _ hfx

theorem placed_conjugate_loop {S : QuotientSurface.{u}} (hc : S.domain = univ)
    {M : Set S.Point} {g : DeckIsometry} {a : PSL2}
    (h : SameBoundaryDeckClass S g a) (ha : realizedDeckLoop S M (pslToIsometryHom a)) :
    realizedDeckLoop S M g := by
  obtain ⟨d,hd⟩ := h
  obtain ⟨K,hK,hM,x,hx,hax⟩ := ha
  have hu (y : ℍ) : y ∈ S.domain := by rw [hc];trivial
  refine ⟨d.val '' K,hK.image _ d.val.continuous.continuousOn,?_,?_⟩
  · rintro _ ⟨y,hy,rfl⟩
    change S.project (d.val y) ∈ M
    rw [← (S.fibers _ (hu y) _ (hu (d.val y))).mpr ⟨d,rfl⟩]
    exact hM hy
  · rcases hd with hd|hd
    · refine ⟨d.val x,mem_image_of_mem _ hx,?_⟩
      rw [hd]
      change d.val (pslToIsometryHom a (d.val.symm (d.val x))) ∈ _
      rw [IsometryEquiv.symm_apply_apply]
      exact mem_image_of_mem _ hax
    · refine ⟨_,mem_image_of_mem _ hax,?_⟩
      rw [hd,map_inv]
      let A := pslToIsometryHom a
      change d.val (A.symm (d.val.symm (d.val (A x)))) ∈ _
      rw [IsometryEquiv.symm_apply_apply,IsometryEquiv.symm_apply_apply]
      exact mem_image_of_mem _ hx

end WP.V5.Local.BorderedSource
