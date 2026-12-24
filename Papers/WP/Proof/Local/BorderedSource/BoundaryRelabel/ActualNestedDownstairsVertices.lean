import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualNestedComponentEquiv
import Papers.WP.Proof.Local.CutTree.Classical

/-! The true downstairs child vertices are exactly the ambient fine
vertices assigned to its original coarse chamber. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000

open Set Function
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.CutNielsen
open WP.V5.Local.CutTree WP.V5.Local.CosetUnfolding

variable (Γ : SurfaceGroup) {r q k : ℕ} (A : Fin r → PSLAxis Γ) (c : CutTree.Vertex Γ A)
local notation "S" => componentSurface Γ A c
local notation "C" => CutTree.componentRegion Γ A c
/-- Matching upstairs fine regions identify the literal child and ambient
orbits. The converse uses the same coarse stabilizer from the point action. -/
theorem original_nested_fine_orbit_iff
    (b : Fin q → PSLAxis (componentSurface Γ A c)) (B : Fin k → PSLAxis Γ)
    (hLocal : IsSimpleCut S b) (hFine : IsSimpleCut Γ B)
    (u v : CutTree.Vertex S b) (p w : CutTree.Vertex Γ B)
    (hp : CutTree.componentRegion Γ B p = C ∩ CutTree.componentRegion S b u)
    (hw : CutTree.componentRegion Γ B w = C ∩ CutTree.componentRegion S b v) :
    downstairsComponent S b u = downstairsComponent S b v ↔
      downstairsComponent Γ B p = downstairsComponent Γ B w := by
  rw [Classical.downstairs_component_orbit S b hLocal,
    Classical.downstairs_component_orbit Γ B hFine]
  have hTranslate (g : Deck Γ) (hg : g ∈ CutTree.componentStabilizer Γ A c) :
      CutTree.componentRegion Γ B (componentAction Γ B g p) =
        C ∩ CutTree.componentRegion S b (componentAction S b ⟨g,Subgroup.mem_map.mpr ⟨g,hg,rfl⟩⟩ u) := by
    rw [componentRegion_move,hp,componentRegion_move]
    rw [Set.image_inter (MulAction.injective (g : PSL2)),
      (mem_componentStabilizer_iff_region Γ A c g).mp hg]
  constructor
  · rintro ⟨d,hd⟩
    obtain ⟨g,hg,he⟩ := Subgroup.mem_map.mp d.property
    have he' : (⟨g,Subgroup.mem_map.mpr ⟨g,hg,rfl⟩⟩ : Deck S) = d := Subtype.ext he
    refine ⟨g,componentRegion_injective Γ B ?_⟩
    rw [hTranslate g hg,he',hd,hw]
  · rintro ⟨g,hg⟩
    obtain ⟨z,hz⟩ := componentRegion_nonempty Γ B p
    have hz' : (g : PSL2) • z ∈ CutTree.componentRegion Γ B w := by
      rw [←hg,componentRegion_move]
      exact mem_image_of_mem _ hz
    have hStab := mem_componentStabilizer_of_point Γ A c g z (hp ▸ hz).1 (hw ▸ hz').1
    let d : Deck S := ⟨g,Subgroup.mem_map.mpr ⟨g,hStab,rfl⟩⟩
    refine ⟨d,?_⟩
    have hEq := hTranslate g hStab
    rw [hg,hw] at hEq
    have hzv : ((g : PSL2) • z) ∈ C ∩ CutTree.componentRegion S b v := hw ▸ hz'
    have hzu := (hEq ▸ hzv).2
    exact hzu.2.symm.trans hzv.2.2

/-- The original native coarse chamber selects exactly one downstairs
fine child for every ambient fine chamber in that coarse orbit. -/
theorem exists_original_nested_downstairs_vertex_equiv
    (b : Fin q → PSLAxis (componentSurface Γ A c)) (B : Fin k → PSLAxis Γ)
    (hLocal : IsSimpleCut S b) (hFine : IsSimpleCut Γ B)
    (hCoarse : CutTree.cutOpen Γ B ⊆ CutTree.cutOpen Γ A)
    (hCut : ∀ z ∈ C, z ∈ CutTree.cutOpen Γ B ↔ z ∈ CutTree.cutOpen S b)
    (hMeet : ∀ u : CutTree.Vertex S b, (C ∩ CutTree.componentRegion S b u).Nonempty) :
    ∃ e : DownstairsVertex S b ≃
        {v : DownstairsVertex Γ B // ∃ w : CutTree.Vertex Γ B,
          CutTree.componentRegion Γ B w ⊆ C ∧ downstairsComponent Γ B w = v},
      ∀ (u : CutTree.Vertex S b) (w : CutTree.Vertex Γ B),
        CutTree.componentRegion Γ B w = C ∩ CutTree.componentRegion S b u →
          (e (downstairsComponent S b u)).val = downstairsComponent Γ B w := by
  classical
  obtain ⟨E,hE⟩ := exists_original_nested_fine_vertex_equiv Γ A c b B hCoarse hCut
  let Y := {v : DownstairsVertex Γ B // ∃ w : CutTree.Vertex Γ B,
    CutTree.componentRegion Γ B w ⊆ C ∧ downstairsComponent Γ B w = v}
  let lift (u : DownstairsVertex S b) := (downstairsComponent_surjective S b u).choose
  have hLift (u : DownstairsVertex S b) : downstairsComponent S b (lift u) = u :=
    (downstairsComponent_surjective S b u).choose_spec
  let U (u : DownstairsVertex S b) := E ⟨lift u,hMeet (lift u)⟩
  let f (u : DownstairsVertex S b) : Y := ⟨downstairsComponent Γ B (U u).val, (U u).val,(U u).property,rfl⟩
  have hf (u : CutTree.Vertex S b) (w : CutTree.Vertex Γ B)
      (hw : CutTree.componentRegion Γ B w = C ∩ CutTree.componentRegion S b u) :
      (f (downstairsComponent S b u)).val = downstairsComponent Γ B w := by
    let d := downstairsComponent S b u
    exact (original_nested_fine_orbit_iff Γ A c b B hLocal hFine (lift d) u (U d).val w
      (hE ⟨lift d,hMeet (lift d)⟩).1 hw).mp (hLift d)
  refine ⟨Equiv.ofBijective f ⟨?_,?_⟩,hf⟩
  · intro u v huv
    have he := congrArg Subtype.val huv
    have h := (original_nested_fine_orbit_iff Γ A c b B hLocal hFine (lift u) (lift v) (U u).val (U v).val
      (hE ⟨lift u,hMeet (lift u)⟩).1 (hE ⟨lift v,hMeet (lift v)⟩).1).mpr he
    exact (hLift u).symm.trans (h.trans (hLift v))
  · rintro ⟨v,w,hw,hv⟩
    obtain ⟨u,hu⟩ := E.surjective ⟨w,hw⟩
    have hReg := (hE u).1
    rw [hu] at hReg
    exact ⟨downstairsComponent S b u.val,Subtype.ext ((hf u.val w hReg).trans hv)⟩

end WP.V5.BoundaryRelabelProposal
