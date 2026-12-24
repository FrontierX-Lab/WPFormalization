import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualMarkedWaistRefinedShores
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualSingletonCutCollapse
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualSingleCuffTreeReadout

/-! The straightened original waist in a marked retained chamber reads
the two actual ambient singleton stabilizers with the appropriate swap. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.CutTree WP.V5.Local.CutNielsen WP.V5.Local.BorderedSource WP.V5.Local.CosetUnfolding

variable (Γ : SurfaceGroup) {m : ℕ} (A : Fin m → PSLAxis Γ) (c : Vertex Γ A)

variable {R : CofiniteSurfaceGroup} (a : PSLAxis R.val) (D : CutSides a)
  (b : PSLAxis (componentSurface Γ A c)) (p : PSLAxis Γ) (f : Deck R.val ≃* Deck (componentSurface Γ A c))

local notation "K" => (Fin.snoc A p : Fin (m+1) → PSLAxis Γ)
local notation "i" => Fin.last m
local notation "p₀" => (K i)
local notation "B" => (fun _ : Fin 1 => p₀)
local notation "C" => original_singleton_cut_collapse Γ K i
local notation "H" => actualSingleCutComponentEquiv Γ p₀

private def original_refined_chamber_inclusion : Deck (componentSurface Γ A c) →* Deck Γ :=
  Subgroup.inclusion (subgroupPSL_le Γ (CutTree.componentStabilizer Γ A c))

/-- A relative principal marking of one genuine waist identifies its
original marked shore subgroups and stable letters in the ambient cut. -/
theorem original_straightened_chamber_waist_embeddings_and_transport
    (E : CutSides p₀) (hA : IsSimpleCut Γ K)
    (ha : InjOn (projection R.val ∘ a.axis) (Ico 0 a.period))
    (hb : InjOn (projection (componentSurface Γ A c) ∘ b.axis) (Ico 0 b.period))
    (hDeck : b.deck = f a.deck) (hAxis : range b.axis = range p.axis)
    (hInside : range p.axis ⊆ componentRegion Γ A c)
    (F : ℍ ≃ₜ ℍ) (hF : IsotopicToIdentity F)
    (hAct : ∀ (g : Deck R.val) (z : ℍ), F ((g : PSL2) • z) = (f g : PSL2) • F z) :
    ∃ flip : Bool,
      (∀ g ∈ FN.componentStabilizer a D.left, original_refined_chamber_inclusion Γ A c (f g) ∈
        FN.componentStabilizer p₀ (if flip then E.right else E.left)) ∧
      (∀ g ∈ FN.componentStabilizer a D.right, original_refined_chamber_inclusion Γ A c (f g) ∈
        FN.componentStabilizer p₀ (if flip then E.left else E.right)) ∧
      ∀ g : Deck R.val,
        (fun z : ℍ => (g : PSL2) • z) '' FN.componentRegion a D.left = FN.componentRegion a D.right →
        (fun z : ℍ => (original_refined_chamber_inclusion Γ A c (f g) : PSL2) • z) ''
            FN.componentRegion p₀ (if flip then E.right else E.left) =
          FN.componentRegion p₀ (if flip then E.left else E.right) := by
  obtain ⟨u,v,huv,_,_,hU,hV,hL,hR,hTransport⟩ :=
    original_geometric_single_waist_refines_exact_shore_decks_in_coarse_chamber Γ A c a D b p f
      ha hb hDeck hAxis hInside F hF hAct
  let W := originalLiftedWall Γ K i 1
  have hW : W.val = range p.axis := by
    change (fun z : ℍ => ((1 : Deck Γ) : PSL2) • z) '' range (p₀).axis = range p.axis
    simp only [Subgroup.coe_one,one_smul,image_id',Fin.snoc_last]
  obtain ⟨hNe,L,hLine,h₀,h₁⟩ := (original_singleton_cut_collapse_shared_wall Γ K i hA huv W
    (hW.symm ▸ hU) (hW.symm ▸ hV) i 1 rfl).2 rfl
  have hWC : L.val = axisWall p₀ := by
    rw [hLine,hW,Fin.snoc_last]
    rfl
  have hE₀ : L.val ⊆ frontier (componentRegion Γ B (H E.left)) := by
    rw [hWC,actualSingleCutComponentEquiv_region]
    exact E.leftFrontier
  have hE₁ : L.val ⊆ frontier (componentRegion Γ B (H E.right)) := by
    rw [hWC,actualSingleCutComponentEquiv_region]
    exact E.rightFrontier
  obtain ⟨_,hE,_,_,_,_,_⟩ := actual_single_cuff_tree_readout Γ p₀ E (hA.1 i)
  have hSimple : IsSimpleCut Γ B :=
    ⟨fun _ => hA.1 i,fun _ _ h => (h (Subsingleton.elim _ _)).elim⟩
  have hBoth := same_wall_neighbor_pairs Γ B hSimple L hNe hE.ne h₀ h₁ hE₀ hE₁
  have hMem (w : Vertex Γ K) (g : Deck R.val)
      (hg : (f g : PSL2) ∈ Deck (componentSurface Γ K w)) : original_refined_chamber_inclusion Γ A c (f g) • C w = C w := by
    obtain ⟨d,hd,he⟩ := Subgroup.mem_map.mp hg
    have he' : d = original_refined_chamber_inclusion Γ A c (f g) := Subtype.ext he
    have hFixed : original_refined_chamber_inclusion Γ A c (f g) • w = w := he' ▸ hd
    rw [←original_singleton_cut_collapse_equivariant,hFixed]
  have hRead {w : Vertex Γ K} {v : CutComponent p₀} (hw : C w = H v) (g : Deck R.val)
      (hg : (f g : PSL2) ∈ Deck (componentSurface Γ K w)) : original_refined_chamber_inclusion Γ A c (f g) ∈ FN.componentStabilizer p₀ v := by
    have h := hMem w g hg
    rw [hw] at h
    have he : original_refined_chamber_inclusion Γ A c (f g) ∈ MulAction.stabilizer (Deck Γ) (H v) := h
    rwa [actualSingleCutComponentEquiv_stabilizer Γ p₀ v] at he
  have hReadMove {x y : CutComponent p₀} (hx : C u = H x) (hy : C v = H y)
      (g : Deck R.val)
      (hg : (fun z : ℍ => (g : PSL2) • z) '' FN.componentRegion a D.left = FN.componentRegion a D.right) :
      (fun z : ℍ => (original_refined_chamber_inclusion Γ A c (f g) : PSL2) • z) ''
          FN.componentRegion p₀ x = FN.componentRegion p₀ y := by
    let k := original_refined_chamber_inclusion Γ A c (f g)
    have hMove : componentAction Γ K k u = v := by
      apply componentRegion_injective Γ K
      rw [componentRegion_move]
      exact (hTransport g).mpr hg
    have hMoved : componentAction Γ B k (C u) = C v := by
      change k • C u = C v
      rw [←original_singleton_cut_collapse_equivariant Γ K i k u]
      change C (componentAction Γ K k u) = C v
      rw [hMove]
    change (fun z : ℍ => (k : PSL2) • z) '' FN.componentRegion p₀ x = FN.componentRegion p₀ y
    rw [←actualSingleCutComponentEquiv_region Γ p₀ x,←actualSingleCutComponentEquiv_region Γ p₀ y,
      ←hx,←hy,←componentRegion_move,hMoved]
  rcases hBoth with h | h
  · exact ⟨false,fun g hg => hRead h.1 g ((hL g).mpr hg),fun g hg => hRead h.2 g ((hR g).mpr hg),
      hReadMove h.1 h.2⟩
  · exact ⟨true,fun g hg => hRead h.1 g ((hL g).mpr hg),fun g hg => hRead h.2 g ((hR g).mpr hg),
      hReadMove h.1 h.2⟩

/-- A relative principal marking of one genuine waist identifies its
original marked side words inside the corresponding ambient actual sides. -/
theorem original_straightened_chamber_waist_word_embeddings
    (E : CutSides p₀) (hA : IsSimpleCut Γ K)
    (ha : InjOn (projection R.val ∘ a.axis) (Ico 0 a.period))
    (hb : InjOn (projection (componentSurface Γ A c) ∘ b.axis) (Ico 0 b.period))
    (hDeck : b.deck = f a.deck) (hAxis : range b.axis = range p.axis)
    (hInside : range p.axis ⊆ componentRegion Γ A c)
    (F : ℍ ≃ₜ ℍ) (hF : IsotopicToIdentity F)
    (hAct : ∀ (g : Deck R.val) (z : ℍ), F ((g : PSL2) • z) = (f g : PSL2) • F z) :
    ∃ flip : Bool,
      (∀ g ∈ FN.componentStabilizer a D.left, original_refined_chamber_inclusion Γ A c (f g) ∈
        FN.componentStabilizer p₀ (if flip then E.right else E.left)) ∧
      (∀ g ∈ FN.componentStabilizer a D.right, original_refined_chamber_inclusion Γ A c (f g) ∈
        FN.componentStabilizer p₀ (if flip then E.left else E.right)) := by
  obtain ⟨flip,hL,hR,_⟩ := original_straightened_chamber_waist_embeddings_and_transport Γ A c a D b p f
    E hA ha hb hDeck hAxis hInside F hF hAct
  exact ⟨flip,hL,hR⟩

#print axioms original_straightened_chamber_waist_word_embeddings

end WP.V5.BoundaryRelabelProposal
