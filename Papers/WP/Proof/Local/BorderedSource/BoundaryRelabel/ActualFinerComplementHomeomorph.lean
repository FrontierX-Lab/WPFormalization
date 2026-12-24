import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.FourPunctureFrameTransposition
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualFourEndedMarkedCompactification
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualSingleCuffGeodesicCrossings
import Papers.WP.Proof.Topology.ClopenRelativeHomeomorph

/-! A marked four-ended comparison identifies the two original cut
complements while keeping all unaltered components pointwise fixed. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
open Set Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

/-- The local change acts on the original punctured chamber and carries
the actual old geodesic trace onto the actual new trace. -/
theorem MarkedFourPunctureCuffPair.exists_cuff_image_homeomorph
    {X : Type*} [TopologicalSpace X] {old new : Set X}
    (D : MarkedFourPunctureCuffPair old new) :
    ∃ H : X ≃ₜ X, H '' old = new := by
  obtain ⟨H,_,_,_,hMarks,hCuff⟩ := four_puncture_frame_outer_transposition D.newFrame
    D.newInsideZero D.newInsideOne D.newOutsideMinusOne
  have hPres (z : ℂ) : z ∈ fourPuncturePlane ↔ H z ∈ fourPuncturePlane := by
    rw [←finite_marked_complement]
    apply not_congr
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨Equiv.swap 0 2 i,(hMarks i).symm⟩
    · rintro ⟨i,hi⟩
      obtain ⟨i,rfl⟩ := (Equiv.swap (0 : Fin 3) 2).surjective i
      exact ⟨i,H.injective ((hMarks i).trans hi)⟩
  let E := ((D.plane.trans (H.subtype hPres)).trans D.plane.symm)
  have hE (p : X) : (Subtype.val ∘ D.plane) (E p) = H ((Subtype.val ∘ D.plane) p) := by
    exact congrArg Subtype.val (D.plane.apply_symm_apply ((H.subtype hPres) (D.plane p)))
  have hOld : (Subtype.val ∘ D.plane) '' old = leftFourPunctureCircle := by
    ext z
    constructor
    · rintro ⟨p,hp,rfl⟩
      exact (D.oldSide p).mp hp
    · intro hz
      let p := D.plane.symm ⟨z,leftFourPunctureCircle_subset hz⟩
      have hp : (D.plane p).val = z := congrArg Subtype.val (D.plane.apply_symm_apply _)
      exact ⟨p,(D.oldSide p).mpr (hp.symm ▸ hz),hp⟩
  refine ⟨E,(Subtype.val_injective.comp D.plane.injective).image_injective ?_⟩
  rw [D.newTrace,←hCuff,←hOld,image_image,image_image]
  exact image_congr fun p _ => hE p

variable {X : Type*} [TopologicalSpace X] {U W A B : Set X}

private def nestedRegionHomeomorph (hW : W ⊆ U) :
    (Subtype.val ⁻¹' W : Set U) ≃ₜ W where
  toFun p := ⟨p.val.val,p.property⟩
  invFun p := ⟨⟨p.val,hW p.property⟩,p.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

private def nestedDifferenceHomeomorph (A : Set X) :
    ↥((Subtype.val ⁻¹' A : Set U)ᶜ) ≃ₜ ↥(U \ A) where
  toFun p := ⟨p.val.val,p.val.property,p.property⟩
  invFun p := ⟨⟨p.val,p.property.1⟩,p.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

/-- Replacing an old curve by its image on a clopen original component
induces a homeomorphism of the two actual finer open complements. -/
theorem original_finer_complements_homeomorph_of_local_change
    (hW : W ⊆ U) (hClopen : IsClopen (Subtype.val ⁻¹' W : Set U))
    (hA : A ⊆ W) (hB : B ⊆ W) (f : W ≃ₜ W)
    (hf : f '' (Subtype.val ⁻¹' A : Set W) = Subtype.val ⁻¹' B) :
    Nonempty (↥(U \ A) ≃ₜ ↥(U \ B)) := by
  let E := nestedRegionHomeomorph hW
  let g := (E.trans f).trans E.symm
  let G := WP.Topology.extendClopenHomeomorph hClopen g
  have hF (p : W) : p.val ∈ A ↔ (f p).val ∈ B := by
    constructor
    · intro hp
      have he : f p ∈ f '' (Subtype.val ⁻¹' A : Set W) := mem_image_of_mem f hp
      rw [hf] at he
      exact he
    · intro hp
      have he : f p ∈ f '' (Subtype.val ⁻¹' A : Set W) := hf.symm ▸ hp
      obtain ⟨q,hq,he⟩ := he
      exact (f.injective he) ▸ hq
  have hG (p : U) : p.val ∈ A ↔ (G p).val ∈ B := by
    by_cases hp : p.val ∈ W
    · have he : G p = (g ⟨p,hp⟩).val :=
        WP.Topology.extendClopenHomeomorph_apply_inside hClopen g ⟨p,hp⟩
      rw [he]
      exact hF ⟨p.val,hp⟩
    · rw [WP.Topology.extendClopenHomeomorph_apply_outside hClopen g hp]
      exact iff_of_false (fun ha => hp (hA ha)) (fun hb => hp (hB hb))
  let H : ↥((Subtype.val ⁻¹' A : Set U)ᶜ) ≃ₜ ↥((Subtype.val ⁻¹' B : Set U)ᶜ) :=
    G.subtype (fun p : U => not_congr (hG p))
  refine ⟨((nestedDifferenceHomeomorph A).symm.trans H).trans (nestedDifferenceHomeomorph B)⟩

#print axioms MarkedFourPunctureCuffPair.exists_cuff_image_homeomorph
#print axioms original_finer_complements_homeomorph_of_local_change

end WP.V5.BoundaryRelabelProposal
