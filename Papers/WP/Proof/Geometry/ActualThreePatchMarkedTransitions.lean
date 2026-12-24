import Papers.WP.Proof.Geometry.ActualFourMarkedSmoothParameterChanges

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace WP.Geometry.ThreePatchTransitions
open SmoothParameterChanges
variable (K : Type) [Field K]

/-- The actual transition of the original conics, through independently normalized P1. -/
def transition (i j : Fin 3) : Curve K i ≅ Curve K j :=
  normalization K i ≪≫ (normalization K j).symm

def mark (i : Fin 3) (j : Fin 4) : Spec (CommRingCat.of (BaseRing K)) ⟶ Curve K i :=
  Prestable.familyMark K (toMarkedBase K i) (labelPermutation i j)

@[reassoc] theorem mark_ground (i : Fin 3) (j : Fin 4) : mark K i j ≫
    Prestable.familyProjection K (toMarkedBase K i) = 𝟙 _ := Prestable.familyMark_section _ _ _

@[reassoc] theorem normalization_inverse_ground (i : Fin 3) : (normalization K i).inv ≫
    Prestable.familyProjection K (toMarkedBase K i) =
      RelativeP1.toBase K (BaseRing K) (SmoothBaseP1.parameterMap K) := by
  rw [← normalization_ground K i, Iso.inv_hom_id_assoc]

@[reassoc] theorem transition_ground (i j : Fin 3) : (transition K i j).hom ≫
    Prestable.familyProjection K (toMarkedBase K j) =
      Prestable.familyProjection K (toMarkedBase K i) := by
  rw [transition, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    normalization_inverse_ground, normalization_ground]

@[reassoc] theorem mark_normalization (i : Fin 3) (j : Fin 4) : mark K i j ≫
    (normalization K i).hom = SmoothBaseP1.standardMarks K j :=
  congrFun (normalization_marks K i) j

@[reassoc] theorem transition_mark (i j : Fin 3) (k : Fin 4) : mark K i k ≫
    (transition K i j).hom = mark K j k := by
  apply (cancel_mono (normalization K j).hom).mp
  rw [transition, Iso.trans_hom, Iso.symm_hom, Category.assoc, Category.assoc,
    Iso.inv_hom_id, Category.comp_id, mark_normalization, mark_normalization]

/-- In ORIGINAL local labels the permutation is pi_j after pi_i inverse. -/
@[reassoc] theorem transition_originalMark (i j : Fin 3) (k : Fin 4) :
    Prestable.familyMark K (toMarkedBase K i) k ≫ (transition K i j).hom =
      Prestable.familyMark K (toMarkedBase K j)
        (labelPermutation j ((labelPermutation i).symm k)) := by
  have h := transition_mark K i j ((labelPermutation i).symm k)
  simpa only [mark, Equiv.apply_symm_apply] using h

theorem transition_self (i : Fin 3) : transition K i i = Iso.refl _ := by
  apply Iso.ext
  change (normalization K i).hom ≫ (normalization K i).inv = 𝟙 _
  exact Iso.hom_inv_id _

/-- All three transitions have their actual common M04 base and whole cocycle. -/
theorem transition_cocycle (i j k : Fin 3) : transition K i j ≪≫ transition K j k =
    transition K i k := by
  apply Iso.ext
  simp only [transition, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id_assoc]

variable {T : Scheme.{0}} (g : T ⟶ Spec (CommRingCat.of (BaseRing K)))

/-- These are genuine Cartesian pullbacks of the SAME original pointed families. -/
def pullbackTransition (i j : Fin 3) :
    pullback (Prestable.familyProjection K (toMarkedBase K i)) g ≅
      pullback (Prestable.familyProjection K (toMarkedBase K j)) g :=
  asIso (pullback.map _ _ _ _ (transition K i j).hom (𝟙 _) (𝟙 _)
    (by rw [Category.comp_id, transition_ground]) (by simp only [Category.comp_id,
      Category.id_comp]))

@[reassoc] theorem pullbackTransition_original (i j : Fin 3) :
    (pullbackTransition K g i j).hom ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ (transition K i j).hom := pullback.lift_fst _ _ _

@[reassoc] theorem pullbackTransition_ground (i j : Fin 3) :
    (pullbackTransition K g i j).hom ≫ pullback.snd _ _ = pullback.snd _ _ := by
  change pullback.lift _ _ _ ≫ pullback.snd _ _ = _
  rw [pullback.lift_snd, Category.comp_id]

def pulledMark (i : Fin 3) (j : Fin 4) : T ⟶
    pullback (Prestable.familyProjection K (toMarkedBase K i)) g :=
  pullback.lift (g ≫ mark K i j) (𝟙 _) (by
    rw [Category.assoc, mark_ground, Category.comp_id, Category.id_comp])

@[reassoc] theorem pulledMark_transition (i j : Fin 3) (k : Fin 4) :
    pulledMark K g i k ≫ (pullbackTransition K g i j).hom = pulledMark K g j k := by
  apply pullback.hom_ext
  · rw [Category.assoc, pullbackTransition_original]
    change pullback.lift _ _ _ ≫ pullback.fst _ _ ≫ _ = pullback.lift _ _ _ ≫ pullback.fst _ _
    rw [pullback.lift_fst_assoc, pullback.lift_fst, Category.assoc, transition_mark]
  · rw [Category.assoc, pullbackTransition_ground]
    change pullback.lift _ _ _ ≫ pullback.snd _ _ = pullback.lift _ _ _ ≫ pullback.snd _ _
    rw [pullback.lift_snd, pullback.lift_snd]

theorem pullbackTransition_cocycle (i j k : Fin 3) :
    pullbackTransition K g i j ≪≫ pullbackTransition K g j k = pullbackTransition K g i k := by
  apply Iso.ext
  apply pullback.hom_ext
  · rw [Iso.trans_hom, Category.assoc, pullbackTransition_original,
      pullbackTransition_original_assoc, pullbackTransition_original]
    exact congrArg (fun f => pullback.fst _ _ ≫ f)
      (congrArg Iso.hom (transition_cocycle K i j k))
  · rw [Iso.trans_hom, Category.assoc, pullbackTransition_ground,
      pullbackTransition_ground, pullbackTransition_ground]

end WP.Geometry.ThreePatchTransitions
