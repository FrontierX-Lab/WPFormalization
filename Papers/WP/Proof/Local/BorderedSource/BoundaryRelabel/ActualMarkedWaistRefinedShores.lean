import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualMarkedSingletonShoreTransport
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualNestedSingletonComponent

/-! The two original dividing or HNN shores occur in the same genuine
refined cofinite cut, with the exact original chamber deck words. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.CutNielsen WP.V5.Local.CutTree WP.V5.Local.CosetUnfolding

variable (Γ : SurfaceGroup) {m : ℕ} (A : Fin m → PSLAxis Γ) (c : Vertex Γ A)

local notation "S" => componentSurface Γ A c
local notation "C" => componentRegion Γ A c

variable {R : CofiniteSurfaceGroup} (a : PSLAxis R.val) (D : CutSides a)
  (b : PSLAxis (componentSurface Γ A c)) (p : PSLAxis Γ) (f : Deck R.val ≃* Deck (componentSurface Γ A c))

local notation "U" => (fun _ : Fin 1 => b)
local notation "A'" => (Fin.snoc A p)

/-- The two fine chambers have the original dividing stabilizers and
every original HNN transporter acts between the same actual shores. -/
theorem original_geometric_single_waist_refines_exact_shore_decks_in_coarse_chamber
    (ha : InjOn (projection R.val ∘ a.axis) (Ico 0 a.period))
    (hb : InjOn (projection S ∘ b.axis) (Ico 0 b.period)) (hDeck : b.deck = f a.deck)
    (hAxis : range b.axis = range p.axis) (hInside : range p.axis ⊆ C)
    (F : ℍ ≃ₜ ℍ) (hF : IsotopicToIdentity F)
    (hAct : ∀ (g : Deck R.val) (z : ℍ), F ((g : PSL2) • z) = (f g : PSL2) • F z) :
    ∃ u v : Vertex Γ A',
      u ≠ v ∧ CutTree.componentRegion Γ A' u ⊆ C ∧ CutTree.componentRegion Γ A' v ⊆ C ∧
      range p.axis ⊆ frontier (CutTree.componentRegion Γ A' u) ∧
      range p.axis ⊆ frontier (CutTree.componentRegion Γ A' v) ∧
      (∀ g : Deck R.val, (f g : PSL2) ∈ Deck (componentSurface Γ A' u) ↔
        g ∈ FN.componentStabilizer a D.left) ∧
      (∀ g : Deck R.val, (f g : PSL2) ∈ Deck (componentSurface Γ A' v) ↔
        g ∈ FN.componentStabilizer a D.right) ∧
      ∀ g : Deck R.val,
        (fun z : ℍ => (f g : PSL2) • z) '' CutTree.componentRegion Γ A' u = CutTree.componentRegion Γ A' v ↔
        (fun z : ℍ => (g : PSL2) • z) '' FN.componentRegion a D.left = FN.componentRegion a D.right := by
  obtain ⟨u,v,hne,hU,hV,hSU,hSV,hOrbit⟩ :=
    original_geometric_single_waist_transports_shore_stabilizers S a D b f ha hb hDeck F hF hAct
  let Rg := CutTree.componentRegion S U
  have hOpen : IsOpen C := componentRegion_isOpen Γ A c
  have hFront {w : Vertex S U} (hw : range b.axis ⊆ frontier (Rg w)) :
      range p.axis ⊆ frontier (C ∩ Rg w) := by
    intro z hz
    have hZ := hw (hAxis.symm ▸ hz)
    have hC := hInside hz
    have hNot : z ∉ interior (C ∩ Rg w) :=
      fun h => hZ.2 (interior_mono inter_subset_right h)
    have hCl : z ∈ closure (C ∩ Rg w) := by
      apply mem_closure_iff.mpr
      intro V hV hMem
      obtain ⟨y,hyV,hyW⟩ := mem_closure_iff.mp hZ.1 (V ∩ C) (hV.inter hOpen) ⟨hMem,hC⟩
      exact ⟨y,hyV.1,hyV.2,hyW⟩
    exact ⟨hCl,hNot⟩
  have hPoint {w : Vertex S U} (hw : range b.axis ⊆ frontier (Rg w)) : (C ∩ Rg w).Nonempty := by
    have hp : p.axis 0 ∈ range p.axis := mem_range_self 0
    have hZ := hw (hAxis.symm ▸ hp)
    obtain ⟨y,hyC,hyS⟩ := mem_closure_iff.mp hZ.1 C hOpen (hInside hp)
    exact ⟨y,hyC,hyS⟩
  obtain ⟨z,hzC,hzu⟩ := hPoint hU
  obtain ⟨w,hwC,hwv⟩ := hPoint hV
  obtain ⟨u',hU',hDU⟩ := original_nested_singleton_component Γ A c b p hAxis hInside u z hzC hzu
  obtain ⟨v',hV',hDV⟩ := original_nested_singleton_component Γ A c b p hAxis hInside v w hwC hwv
  have hne' : u' ≠ v' := by
    intro he
    have hx : z ∈ CutTree.componentRegion Γ A' u' := hU'.symm ▸ ⟨hzC,hzu⟩
    have hx' : z ∈ Rg v := (hV' ▸ he ▸ hx).2
    exact hne (hzu.2.symm.trans hx'.2)
  have hMem (g : Deck S) (u : Vertex S U) :
      (g : PSL2) ∈ Deck (componentSurface S U u) ↔ g ∈ CutTree.componentStabilizer S U u := by
    constructor
    · rintro ⟨d,hd,he⟩
      exact (Subtype.ext he : d = g) ▸ hd
    · exact fun h => Subgroup.mem_map.mpr ⟨g,h,rfl⟩
  refine ⟨u',v',hne',hU'.symm ▸ inter_subset_left,hV'.symm ▸ inter_subset_left,
    hU'.symm ▸ hFront hU,hV'.symm ▸ hFront hV,
    fun g => ?_,fun g => ?_,fun g => ?_⟩
  · rw [hDU,hMem,hSU]
  · rw [hDV,hMem,hSV]
  · have hC (g : Deck S) : (fun z : ℍ => (g : PSL2) • z) '' C = C := by
      obtain ⟨d,hd,he⟩ := Subgroup.mem_map.mp g.property
      change (d : PSL2) = (g : PSL2) at he
      have h := (mem_componentStabilizer_iff_region Γ A c d).mp hd
      rwa [he] at h
    rw [←hOrbit,hU',hV',image_inter (isometry_smul ℍ (f g : PSL2)).injective,hC,←componentRegion_move]
    constructor
    · intro he
      have hW : w ∈ Rg (componentAction S U (f g) u) := (he.symm ▸ (show w ∈ C ∩ Rg v from ⟨hwC,hwv⟩)).2
      exact hW.2.symm.trans hwv.2
    · intro he
      rw [he]

#print axioms original_geometric_single_waist_refines_exact_shore_decks_in_coarse_chamber

/-- The two fine chambers have the original dividing stabilizers and
every original HNN transporter acts between the same actual shores. -/
theorem original_geometric_single_waist_refines_exact_shore_decks
    (ha : InjOn (projection R.val ∘ a.axis) (Ico 0 a.period))
    (hb : InjOn (projection S ∘ b.axis) (Ico 0 b.period)) (hDeck : b.deck = f a.deck)
    (hAxis : range b.axis = range p.axis) (hInside : range p.axis ⊆ C)
    (F : ℍ ≃ₜ ℍ) (hF : IsotopicToIdentity F)
    (hAct : ∀ (g : Deck R.val) (z : ℍ), F ((g : PSL2) • z) = (f g : PSL2) • F z) :
    ∃ u v : Vertex Γ A',
      u ≠ v ∧ range p.axis ⊆ frontier (CutTree.componentRegion Γ A' u) ∧
      range p.axis ⊆ frontier (CutTree.componentRegion Γ A' v) ∧
      (∀ g : Deck R.val, (f g : PSL2) ∈ Deck (componentSurface Γ A' u) ↔
        g ∈ FN.componentStabilizer a D.left) ∧
      (∀ g : Deck R.val, (f g : PSL2) ∈ Deck (componentSurface Γ A' v) ↔
        g ∈ FN.componentStabilizer a D.right) ∧
      ∀ g : Deck R.val,
        (fun z : ℍ => (f g : PSL2) • z) '' CutTree.componentRegion Γ A' u = CutTree.componentRegion Γ A' v ↔
        (fun z : ℍ => (g : PSL2) • z) '' FN.componentRegion a D.left = FN.componentRegion a D.right := by
  obtain ⟨u,v,hne,_,_,hU,hV,hL,hR,hE⟩ :=
    original_geometric_single_waist_refines_exact_shore_decks_in_coarse_chamber Γ A c a D b p f
      ha hb hDeck hAxis hInside F hF hAct
  exact ⟨u,v,hne,hU,hV,hL,hR,hE⟩

#print axioms original_geometric_single_waist_refines_exact_shore_decks

end WP.V5.BoundaryRelabelProposal
