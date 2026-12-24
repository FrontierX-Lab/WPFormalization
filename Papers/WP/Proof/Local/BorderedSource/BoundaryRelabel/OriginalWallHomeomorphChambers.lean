import Papers.WP.Proof.Local.CutTree.Regions
import Papers.WP.Proof.Local.CoreSL.CoreBoundary

/-! An equivariant original marked map carrying the actual selected
wall ranges transports any ordered subfamily of the cut and its based groups. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
open Set Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.FN WP.V5.Local.Representation
open WP.V5.Local.CutTree WP.V5.Local.CoreSL

variable {Γ Λ : SurfaceGroup} {m k : ℕ}
  (A : Fin m → PSLAxis Γ) (B : Fin m → PSLAxis Λ)
  (H : ℍ ≃ₜ ℍ) (E : Deck Γ ≃* Deck Λ)
  (hAct : ∀ g : Deck Γ, ∀ z : ℍ, H ((g : PSL2) • z) = (E g : PSL2) • H z)
  (hWall : ∀ i, H '' range (A i).axis = range (B i).axis)
  (ι : Fin k → Fin m)

include E hAct hWall in
/-- Literal image of selected physical wall ranges implies exact
transport of the original upstairs open complements. -/
theorem original_wall_homeomorph_cutOpen :
    ∀ z : ℍ, z ∈ cutOpen Γ (A ∘ ι) ↔ H z ∈ cutOpen Λ (B ∘ ι) := by
  intro z
  change projection Γ z ∉ downstairsCut Γ (A ∘ ι) ↔
    projection Λ (H z) ∉ downstairsCut Λ (B ∘ ι)
  apply not_congr
  constructor
  · intro hz
    obtain ⟨i,hz⟩ := mem_iUnion.mp hz
    obtain ⟨p,hp,he⟩ := hz
    obtain ⟨g,hg⟩ := (projection_eq_iff Γ p z).mp he
    have hP : H p ∈ range (B (ι i)).axis := hWall (ι i) ▸ mem_image_of_mem H hp
    apply mem_iUnion.mpr
    exact ⟨i,H p,hP,(projection_eq_iff Λ (H p) (H z)).mpr
      ⟨E g,(hAct g p).symm.trans (congrArg H hg)⟩⟩
  · intro hz
    obtain ⟨i,hz⟩ := mem_iUnion.mp hz
    obtain ⟨p,hp,he⟩ := hz
    have hP : p ∈ H '' range (A (ι i)).axis := (hWall (ι i)).symm ▸ hp
    obtain ⟨p₀,hp₀,rfl⟩ := hP
    obtain ⟨g,hg⟩ := (projection_eq_iff Λ (H p₀) (H z)).mp he
    let d := E.symm g
    have hd : H ((d : PSL2) • p₀) = H z := by
      rw [hAct,show E d = g from E.apply_symm_apply g]
      exact hg
    exact mem_iUnion.mpr ⟨i,p₀,hp₀,(projection_eq_iff Γ p₀ z).mpr ⟨d,H.injective hd⟩⟩

include hAct hWall in
/-- Every actual remaining chamber and its based deck subgroup are
carried by the same original cross-group conjugacy. -/
theorem original_wall_homeomorph_chambers_and_stabilizers :
    ∃ C : Vertex Γ (A ∘ ι) ≃ Vertex Λ (B ∘ ι),
      (∀ g : Deck Γ, ∀ v, C (componentAction Γ (A ∘ ι) g v) =
        componentAction Λ (B ∘ ι) (E g) (C v)) ∧
      (∀ v, H '' componentRegion Γ (A ∘ ι) v = componentRegion Λ (B ∘ ι) (C v)) ∧
      ∀ v, (componentStabilizer Γ (A ∘ ι) v).map E.toMonoidHom =
        componentStabilizer Λ (B ∘ ι) (C v) := by
  let J := H.subtype (original_wall_homeomorph_cutOpen A B H E hAct hWall ι)
  let C := componentEquiv J
  have hEqui (g : Deck Γ) (v : Vertex Γ (A ∘ ι)) :
      C (componentAction Γ (A ∘ ι) g v) = componentAction Λ (B ∘ ι) (E g) (C v) := by
    obtain ⟨p,rfl⟩ := ConnectedComponents.surjective_coe v
    rw [componentAction_mk,componentEquiv_mk,componentEquiv_mk,componentAction_mk]
    exact congrArg ConnectedComponents.mk (Subtype.ext (hAct g p.val))
  refine ⟨C,hEqui,?_,?_⟩
  · intro v
    ext z
    constructor
    · rintro ⟨x,⟨hx,hxv⟩,rfl⟩
      let p : CutPoint Γ (A ∘ ι) := ⟨x,hx⟩
      refine ⟨(J p).property,?_⟩
      change ConnectedComponents.mk (J p) = C v
      exact (componentEquiv_mk J p).symm.trans (congrArg C hxv)
    · rintro ⟨hz,hzv⟩
      let p : CutPoint Λ (B ∘ ι) := ⟨z,hz⟩
      have hP : ConnectedComponents.mk (J.symm p) = v := by
        apply C.injective
        rw [componentEquiv_mk,J.apply_symm_apply]
        exact hzv
      refine ⟨(J.symm p).val,⟨(J.symm p).property,hP⟩,?_⟩
      exact congrArg Subtype.val (J.apply_symm_apply p)
  · intro v
    ext d
    constructor
    · rintro ⟨g,hg,rfl⟩
      apply (mem_componentStabilizer_iff Λ (B ∘ ι) _ _).mpr
      change componentAction Λ (B ∘ ι) (E g) (C v) = C v
      rw [←hEqui,(mem_componentStabilizer_iff Γ (A ∘ ι) _ _).mp hg]
    · intro hd
      let g := E.symm d
      refine ⟨g,?_ ,E.apply_symm_apply d⟩
      apply (mem_componentStabilizer_iff Γ (A ∘ ι) _ _).mpr
      apply C.injective
      rw [hEqui,show E g = d from E.apply_symm_apply d]
      exact (mem_componentStabilizer_iff Λ (B ∘ ι) _ _).mp hd

#print axioms original_wall_homeomorph_cutOpen
#print axioms original_wall_homeomorph_chambers_and_stabilizers

end WP.V5.BoundaryRelabelProposal
