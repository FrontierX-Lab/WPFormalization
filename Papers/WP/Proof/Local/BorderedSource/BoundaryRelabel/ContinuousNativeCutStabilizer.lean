import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ContinuousNativeChamber
import Papers.WP.Proof.Local.CutNielsen.Scope

/-! The very same marked words stabilize a chosen moving cut chamber
throughout an arbitrary connected parameter space. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.CutTree

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.CutNielsen WP.V5.Local.CosetUnfolding
open WP.Geometry.HyperbolicModel.Axial

private theorem mem_componentSurface_deck_iff (Γ : SurfaceGroup)
    {k : ℕ} (cut : Fin k → PSLAxis Γ) (x : CutPoint Γ cut) (g : Deck Γ) :
    (g : PSL2) ∈ Deck (componentSurface Γ cut (ConnectedComponents.mk x)) ↔
      ConnectedComponents.mk x = ConnectedComponents.mk (pointMove Γ cut g x) := by
  change (g : PSL2) ∈ (componentStabilizer Γ cut (ConnectedComponents.mk x)).map
    (Deck Γ).subtype ↔ _
  constructor
  · rintro ⟨d,hd,hEq⟩
    have he : d = g := Subtype.ext hEq
    subst d
    exact ((mem_componentStabilizer_iff Γ cut _ g).mp hd).symm
  · intro h
    exact ⟨g,(mem_componentStabilizer_iff Γ cut _ g).mpr h.symm,rfl⟩

variable {T H : Type*} [TopologicalSpace T] [PreconnectedSpace T]

/-- The actual deck subgroup selected by a coarser cut is the same
subgroup of marked words at every value of the moving twist. -/
theorem continuous_framed_cut_stabilizer_preimage
    (Γ : T → SurfaceGroup) {k : ℕ} (cut : ∀ t, Fin k → PSLAxis (Γ t))
    (P : T → Fin k → PSL2) (hP : ∀ i, Continuous fun t => P t i)
    (hAxis : ∀ t i, range (cut t i).axis = range (fun z : ℝ => P t i • axis z))
    (hol : H → C(T,PSL2)) (hDeck : ∀ t, range (fun h => hol h t) = Deck (Γ t))
    (x : T → ℍ) (hx : Continuous x) (hX : ∀ t, x t ∈ cutOpen (Γ t) (cut t))
    (s t : T) (b : H) :
    hol b s ∈ Deck (componentSurface (Γ s) (cut s) (ConnectedComponents.mk ⟨x s,hX s⟩)) ↔
      hol b t ∈ Deck (componentSurface (Γ t) (cut t) (ConnectedComponents.mk ⟨x t,hX t⟩)) := by
  let g (u : T) : Deck (Γ u) := ⟨hol b u,by
    change hol b u ∈ (Deck (Γ u) : Set PSL2)
    rw [← hDeck u]
    exact ⟨b,rfl⟩⟩
  let y (u : T) := hol b u • x u
  have hy : Continuous y := (hol b).continuous.smul hx
  have hY (u : T) : y u ∈ cutOpen (Γ u) (cut u) :=
    (cutOpen_deck (Γ u) (cut u) (g u) (x u)).mpr (hX u)
  have hTest (u : T) :
      hol b u ∈ Deck (componentSurface (Γ u) (cut u) (ConnectedComponents.mk ⟨x u,hX u⟩)) ↔
      ConnectedComponents.mk (⟨x u,hX u⟩ : CutPoint (Γ u) (cut u)) =
        ConnectedComponents.mk (⟨y u,hY u⟩ : CutPoint (Γ u) (cut u)) :=
    mem_componentSurface_deck_iff (Γ u) (cut u) ⟨x u,hX u⟩ (g u)
  exact (hTest s).trans ((continuous_framed_cut_component_const Γ cut P hP hAxis hol hDeck
    x y hx hy hX hY s t).trans (hTest t).symm)

#print axioms continuous_framed_cut_stabilizer_preimage

end WP.V5.Local.CutTree
