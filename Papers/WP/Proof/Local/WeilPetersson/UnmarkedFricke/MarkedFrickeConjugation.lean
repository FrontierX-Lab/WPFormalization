import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualPhysicalTwistUniqueness
import Papers.WP.Proof.Local.WeilPetersson.RawFricke.RepresentationTopology
import Papers.WP.Proof.Spectral.Huang.PantsConjugacy.MarkedConjugacy

/-! Original PSL conjugation acts continuously on actual fixed-length raw
holonomies, and the original marked class map is open. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Function Topology
open scoped MatrixGroups

namespace WP.V5.Local.BorderedWP

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation
open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal WP.V5.Spectral.PantsConjugacyProof

variable {R : CofiniteSurfaceGroup} {n : ℕ} {P : PeripheralSystem R.val n} {L : Fin n → ℝ}

/-- The literal conjugate of one actual mixed marked holonomy. -/
def markedFrickeConjugate (c : PSL2) (ρ : MarkedRepresentation P L) : MarkedRepresentation P L :=
  (original_bordered_postconjugated_representative ρ c).choose

/-- Evaluation on the same original deck word reads actual PSL conjugation. -/
theorem markedFrickeConjugate_hom (c : PSL2) (ρ : MarkedRepresentation P L) (w : Deck R.val) :
    (markedFrickeConjugate c ρ).val.hom w = c * ρ.val.hom w * c⁻¹ :=
  (original_bordered_postconjugated_representative ρ c).choose_spec.2 w

/-- Conjugating the raw holonomy preserves its original marked class. -/
theorem toMarkedClass_markedFrickeConjugate (c : PSL2) (ρ : MarkedRepresentation P L) :
    toMarkedClass (markedFrickeConjugate c ρ) = toMarkedClass ρ :=
  (original_bordered_postconjugated_representative ρ c).choose_spec.1

/-- The actual original holonomy conjugation is jointly continuous for the
given marked representation topology. -/
theorem continuous_markedFrickeConjugate :
    Continuous (fun t : PSL2 × MarkedRepresentation P L => markedFrickeConjugate t.1 t.2) := by
  apply Topology.IsInducing.subtypeVal.continuous_iff.mpr
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro w
  have hEval : Continuous (fun t : PSL2 × MarkedRepresentation P L => t.2.val.hom w) :=
    (continuous_representation_evaluation R w).comp (continuous_subtype_val.comp continuous_snd)
  exact ((continuous_fst.mul hEval).mul continuous_fst.inv).congr
    (fun t => (markedFrickeConjugate_hom t.1 t.2 w).symm)

private theorem markedFrickeConjugate_inverse (c : PSL2) (ρ : MarkedRepresentation P L) :
    markedFrickeConjugate c⁻¹ (markedFrickeConjugate c ρ) = ρ := by
  apply Subtype.ext
  apply (show Injective (fun v : Representation R => v.hom) from by
    rintro ⟨a⟩ ⟨b⟩ h
    exact congrArg Representation.mk h)
  ext w
  rw [markedFrickeConjugate_hom,markedFrickeConjugate_hom]
  group

private def markedFrickeConjugatingHomeomorph (c : PSL2) :
    MarkedRepresentation P L ≃ₜ MarkedRepresentation P L where
  toFun := markedFrickeConjugate c
  invFun := markedFrickeConjugate c⁻¹
  left_inv := markedFrickeConjugate_inverse c
  right_inv := fun ρ => by simpa only [inv_inv] using markedFrickeConjugate_inverse c⁻¹ ρ
  continuous_toFun := continuous_markedFrickeConjugate.comp (continuous_const.prodMk continuous_id)
  continuous_invFun := continuous_markedFrickeConjugate.comp (continuous_const.prodMk continuous_id)

/-- The open quotient is the original fixed-length PSL conjugacy quotient. -/
theorem isOpenMap_toMarkedClass : IsOpenMap (toMarkedClass (P := P) (L := L)) := by
  intro U hU
  let p : MarkedRepresentation P L → MarkedClass P L := toMarkedClass
  have hQ : IsQuotientMap p := isQuotientMap_quot_mk
  apply hQ.isCoinducing.isOpen_preimage.mp
  have hEq : p ⁻¹' (p '' U) =
      ⋃ c : PSL2, (markedFrickeConjugatingHomeomorph (P := P) (L := L) c) '' U := by
    ext ρ
    constructor
    · rintro ⟨σ,hσ,hEq⟩
      obtain ⟨c,hc⟩ := conjugate_of_marked_class_eq σ ρ hEq
      refine mem_iUnion.mpr ⟨c⁻¹,σ,hσ,?_⟩
      apply Subtype.ext
      apply (show Injective (fun v : Representation R => v.hom) from by
        rintro ⟨a⟩ ⟨b⟩ h
        exact congrArg Representation.mk h)
      ext w
      change (markedFrickeConjugate c⁻¹ σ).val.hom w = ρ.val.hom w
      rw [markedFrickeConjugate_hom,hc,inv_inv]
    · intro h
      obtain ⟨c,σ,hσ,rfl⟩ := mem_iUnion.mp h
      exact ⟨σ,hσ,(toMarkedClass_markedFrickeConjugate c σ).symm⟩
  rw [hEq]
  exact isOpen_iUnion fun c => (markedFrickeConjugatingHomeomorph (P := P) (L := L) c).isOpenMap U hU

end WP.V5.Local.BorderedWP
