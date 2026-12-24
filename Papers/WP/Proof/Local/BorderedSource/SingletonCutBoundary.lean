import Papers.WP.Proof.Local.BorderedSource.FiniteAreaCutModel
import Papers.WP.Proof.Topology.ActualFiniteCutSideCatalogEquivalence
import Papers.WP.Proof.Geometry.ActualRelativeExteriorConsequences.NativeCardinality

/-! A separating single waist has one real boundary circle in each
side even when one complete ambient shore has infinite area. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
open Set
open scoped UpperHalfPlane MatrixGroups Topology

namespace WP.Geometry.HyperbolicModel.FiniteCut

open ConvexDomain PrimitiveAxisBridge MarkedCut GlobalFactory
open WP.V5.Stage1.ExteriorConsequences (connectedComponentsEquiv)

variable (Δ : Subgroup SL(2,ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  (c : Classes.Primitive Δ)
local notation "F" => (Singleton.singleton c : Finset (Classes.Primitive Δ))
local notation "B" z:max => boundary (pieceGroup Δ F z) (pieceDomain Δ F z)

/-- Each actual singleton cut component has nonempty frontier, and hence
a genuine projected boundary component. -/
private theorem singleton_boundary_nonempty (z : ℍ) (hz : z ∈ cutOpen Δ F) :
    Nonempty (ConnectedComponents (B z)) := by
  have hFront : (frontier (pieceDomain Δ F z)).Nonempty := by
    let := Axial.CyclicCoordinates.planeCoordinates.symm.pathConnectedSpace
    rw [nonempty_frontier_iff]
    constructor
    · exact ⟨z,subset_closure (mem_cutComponent Δ F z hz)⟩
    · rintro hUniv
      have hI := pieceDomain_interior_eq_component Δ F z hz
      rw [hUniv,interior_univ] at hI
      let w := (Classes.representative Δ c).axis 0
      have hW : w ∈ cutComponent Δ F z := hI ▸ mem_univ w
      have hCut : w ∈ upstairsCut Δ F := ⟨c,by simp,w,mem_range_self 0,rfl⟩
      exact (cutComponent_subset Δ F z hW) hCut
  obtain ⟨x,hx⟩ := hFront
  exact ⟨ConnectedComponents.mk (boundaryProjection (pieceGroup Δ F z) (pieceDomain Δ F z)
    (pieceDomain_invariant Δ F z) (pieceDomain_closed Δ F z) ⟨x,hx⟩)⟩

/-- Both signed half-sides are genuine, and each of two distinct original
components uses one. No assumption about finite area of the ambient
surface, or about the genus of the chosen shore, enters this count. -/
theorem separating_singleton_cut_boundary_card
    (hs : InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
      (Ico 0 (Classes.length Δ c)))
    (x y : ℍ) (hx : x ∈ cutOpen Δ F) (hy : y ∈ cutOpen Δ F)
    (hSep : OrbitSurface.projection Δ x ∉ ambientComponentImage Δ F y) :
    Nat.card (ConnectedComponents (B y)) = 1 := by
  classical
  let v := factoryVertex Δ F y hy
  let u := factoryVertex Δ F x hx
  have hUV : u ≠ v := by
    intro he
    apply hSep
    have hY : ambientComponentImage Δ F y = componentImage Δ F v := factory_image_eq Δ F y hy
    have hX : ambientComponentImage Δ F x = componentImage Δ F u := factory_image_eq Δ F x hx
    rw [hY,←he,←hX]
    exact ⟨x,mem_cutComponent Δ F x hx,rfl⟩
  let K (s : Components Δ F) := ConnectedComponents (B (GlobalFactory.lift Δ F s))
  let hS (d : Classes.Primitive Δ) (hd : d ∈ F) :=
    (Finset.mem_singleton.mp hd).symm ▸ hs
  have hD (d : Classes.Primitive Δ) (hd : d ∈ F) (e : Classes.Primitive Δ)
      (he : e ∈ F) (hn : d ≠ e) : Disjoint (Classes.trace Δ d) (Classes.trace Δ e) :=
    (hn ((Finset.mem_singleton.mp hd).trans (Finset.mem_singleton.mp he).symm)).elim
  let h := (factoryPointTransport Δ F y hy).toHomeomorph
  let r : B y ≃ₜ B (GlobalFactory.lift Δ F v) :=
    h.subtype (factoryPointTransport_boundary Δ F y hy)
  have hE : Nat.card (ConnectedComponents (B y)) = Nat.card (K v) :=
    Nat.card_congr (connectedComponentsEquiv r)
  have hTwo : Nat.card (Σ s : Components Δ F, K s) = 2 := by
    rw [Nat.card_congr (globalSideEquiv Δ F hS hD),Nat.card_prod]
    simp
  let : Finite (K v) := finite_cut_boundary_components Δ F hS hD _ (lift_mem Δ F v)
  let : Nonempty (K v) := singleton_boundary_nonempty Δ c _ (lift_mem Δ F v)
  let : Finite (Σ s : Components Δ F, K s) := Finite.of_equiv _ (globalSideEquiv Δ F hS hD).symm
  let a : K u := Classical.choice (singleton_boundary_nonempty Δ c _ (lift_mem Δ F u))
  let map : K v ⊕ Unit → Σ s : Components Δ F, K s :=
    Sum.elim (Sigma.mk v) (fun _ => ⟨u,a⟩)
  have hMap : Function.Injective map := by
    intro b d hbd
    rcases b with b | b <;> rcases d with d | d
    · exact congrArg Sum.inl (Sigma.mk.inj_iff.mp hbd).2.eq
    · exact (hUV (congrArg Sigma.fst hbd).symm).elim
    · exact (hUV (congrArg Sigma.fst hbd)).elim
    · exact congrArg Sum.inr (Subsingleton.elim b d)
  have hSmall := Nat.card_le_card_of_injective map hMap
  rw [Nat.card_sum,Nat.card_eq_fintype_card (α:=Unit),Fintype.card_unit,hTwo] at hSmall
  have hPos : 0 < Nat.card (K v) := Nat.card_pos
  rw [hE]
  omega

end WP.Geometry.HyperbolicModel.FiniteCut
