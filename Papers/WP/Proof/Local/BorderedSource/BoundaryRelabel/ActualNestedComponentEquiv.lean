import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualNestedFiniteComponent
import Papers.WP.Proof.Local.DisjointCarriers.PrescribedGraphCuspUniqueness

/-! Inside each fixed coarse chamber, the child vertices and the ambient
fine vertices are identified with their true deck groups. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

open Set Function
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.CutNielsen
open WP.V5.Local.CutTree WP.V5.Local.CosetUnfolding WP.V5.Local.CoreEndsDictionary

variable (Γ : SurfaceGroup) {r q k : ℕ} (A : Fin r → PSLAxis Γ) (c : CutTree.Vertex Γ A)

local notation "S" => componentSurface Γ A c
local notation "C" => CutTree.componentRegion Γ A c

private theorem component_eq_of_common_point {G : SurfaceGroup} {p : ℕ}
    {T : Fin p → PSLAxis G} {u v : CutTree.Vertex G T} {z : ℍ}
    (hu : z ∈ CutTree.componentRegion G T u) (hv : z ∈ CutTree.componentRegion G T v) : u = v := by
  obtain ⟨hz,hu⟩ := hu
  obtain ⟨_,hv⟩ := hv
  exact hu.symm.trans hv

/-- A whole-plane child chamber meeting the retained coarse chamber is
identified with an ambient fine chamber inside that same coarse chamber. -/
theorem exists_original_nested_fine_vertex_equiv
    (b : Fin q → PSLAxis (componentSurface Γ A c)) (B : Fin k → PSLAxis Γ)
    (hCoarse : CutTree.cutOpen Γ B ⊆ CutTree.cutOpen Γ A)
    (hCut : ∀ z ∈ C, z ∈ CutTree.cutOpen Γ B ↔ z ∈ CutTree.cutOpen S b) :
    ∃ e : {u : CutTree.Vertex S b // (C ∩ CutTree.componentRegion S b u).Nonempty} ≃
        {w : CutTree.Vertex Γ B // CutTree.componentRegion Γ B w ⊆ C},
      ∀ u, CutTree.componentRegion Γ B (e u).val = C ∩ CutTree.componentRegion S b u.val ∧
        Deck (componentSurface Γ B (e u).val) = Deck (componentSurface S b u.val) := by
  classical
  let U := {u : CutTree.Vertex S b // (C ∩ CutTree.componentRegion S b u).Nonempty}
  let W := {w : CutTree.Vertex Γ B // CutTree.componentRegion Γ B w ⊆ C}
  have hOne (u : U) : ∃ w : CutTree.Vertex Γ B,
      CutTree.componentRegion Γ B w = C ∩ CutTree.componentRegion S b u.val ∧
      Deck (componentSurface Γ B w) = Deck (componentSurface S b u.val) := by
    obtain ⟨p,hp,hp'⟩ := u.property
    exact original_nested_cut_component_of_open_iff Γ A c B b hCoarse hCut u.val p hp hp'
  choose w hw using hOne
  let f (u : U) : W := ⟨w u,(hw u).1.trans_subset inter_subset_left⟩
  have hInjective : Injective f := by
    intro u v hv
    obtain ⟨p,hp,hp'⟩ := u.property
    have hF : w u = w v := congrArg Subtype.val hv
    have hEq : C ∩ CutTree.componentRegion S b u.val = C ∩ CutTree.componentRegion S b v.val :=
      (hw u).1.symm.trans ((congrArg (CutTree.componentRegion Γ B) hF).trans (hw v).1)
    have hP : p ∈ C ∩ CutTree.componentRegion S b v.val := hEq ▸ (show p ∈ C ∩ CutTree.componentRegion S b u.val from ⟨hp,hp'⟩)
    exact Subtype.ext (component_eq_of_common_point hp' hP.2)
  have hSurjective : Surjective f := by
    intro v
    obtain ⟨p,hp⟩ := componentRegion_nonempty Γ B v.val
    have hpC : p ∈ C := v.property hp
    have hpOpen : p ∈ CutTree.cutOpen S b := (hCut p hpC).mp hp.1
    let u : CutTree.Vertex S b := ConnectedComponents.mk (⟨p,hpOpen⟩ : CutTree.CutPoint S b)
    have hpU : p ∈ CutTree.componentRegion S b u := ⟨hpOpen,rfl⟩
    let u' : U := ⟨u,⟨p,hpC,hpU⟩⟩
    have hP : p ∈ CutTree.componentRegion Γ B (w u') := (hw u').1.symm ▸ (show p ∈ C ∩ CutTree.componentRegion S b u from ⟨hpC,hpU⟩)
    exact ⟨u',Subtype.ext (component_eq_of_common_point hP hp)⟩
  exact ⟨Equiv.ofBijective f ⟨hInjective,hSurjective⟩,fun u => hw u⟩

/-- The genuine ambient and local stabilizers fix the same original
peripheral word at corresponding fine vertices. -/
theorem original_nested_fine_deck_fixes_iff
    (b : Fin q → PSLAxis (componentSurface Γ A c)) (B : Fin k → PSLAxis Γ)
    (u : CutTree.Vertex S b) (w : CutTree.Vertex Γ B)
    (hDeck : Deck (componentSurface Γ B w) = Deck (componentSurface S b u))
    (d : Deck S) :
    componentAction Γ B ⟨d,subgroupPSL_le Γ (CutTree.componentStabilizer Γ A c) d.property⟩ w = w ↔
      componentAction S b d u = u := by
  let g : Deck Γ := ⟨d,subgroupPSL_le Γ (CutTree.componentStabilizer Γ A c) d.property⟩
  have hMem {G : SurfaceGroup} {n : ℕ} (T : Fin n → PSLAxis G) (v : CutTree.Vertex G T) (e : Deck G) :
      ((e : PSL2) ∈ Deck (componentSurface G T v)) ↔ componentAction G T e v = v := by
    change (e : PSL2) ∈ (CutTree.componentStabilizer G T v).map (Deck G).subtype ↔ _
    rw [Subgroup.mem_map,← mem_componentStabilizer_iff G T v e]
    exact ⟨fun ⟨f,hf,he⟩ => (Subtype.ext he : f = e) ▸ hf,fun he => ⟨e,he,rfl⟩⟩
  change componentAction Γ B g w = w ↔ _
  rw [← hMem B w g,← hMem b u d,hDeck]

/-- The actual primitive parabolic at a retained original cusp is assigned
to the corresponding ambient fine vertex by the literal stabilizer match. -/
theorem original_nested_fine_peripheral_cusp_vertex
    (b : Fin q → PSLAxis (componentSurface Γ A c)) (B : Fin k → PSLAxis Γ)
    (hFine : IsSimpleCut Γ B) (u : CutTree.Vertex S b) (w : CutTree.Vertex Γ B)
    (hDeck : Deck (componentSurface Γ B w) = Deck (componentSurface S b u))
    (d : Deck S) (hd : IsParabolicPSL (d : PSL2))
    (hFix : componentAction S b d u = u) :
    let g : Deck Γ := ⟨d,subgroupPSL_le Γ (CutTree.componentStabilizer Γ A c) d.property⟩
    ∀ v : CutTree.Vertex Γ B, componentAction Γ B g v = v ↔ v = w := by
  intro g v
  obtain ⟨w₀,_,hUnique⟩ := parabolic_fixes_unique_native_component Γ B hFine g hd
  have hw : componentAction Γ B g w = w :=
    (original_nested_fine_deck_fixes_iff Γ A c b B u w hDeck d).mpr hFix
  exact ⟨fun hv => (hUnique v hv).trans (hUnique w hw).symm,fun h => h.symm ▸ hw⟩

end WP.V5.BoundaryRelabelProposal
