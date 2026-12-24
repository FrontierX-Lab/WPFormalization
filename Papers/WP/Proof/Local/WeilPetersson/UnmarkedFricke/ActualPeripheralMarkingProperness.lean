import Papers.WP.Proof.Local.WeilPetersson.UnmarkedFricke.ActualTotalMarkedFrickeCompactLifts
import Papers.WP.Proof.Local.WeilPetersson.UnmarkedFricke.ActualPositivePeripheralConjugators
import Papers.WP.Proof.Local.WeilPetersson.UnmarkedFricke.ActualCuspPeripheralConjugators
import Papers.WP.Proof.Local.WeilPetersson.UnmarkedFricke.ActualZeroFrickeCompactWords
import Papers.WP.Proof.Local.WeilPetersson.UnmarkedFricke.ActualMarkingPropernessReduction
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualTotalMarkingPropernessReduction

/-! The original marking actions with a labelled end use the compact
conjugator normal form of that same physical peripheral generator. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped MatrixGroups

namespace WP.V5.Local.BorderedSource

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.BorderedWP

variable {R : CofiniteSurfaceGroup} {n : ℕ} (P : PeripheralSystem R.val n)

private theorem total_peripheral_compact_conjugators (Z : Set (Fin n))
    (M : GeometricMarkingGroup P) (i : Fin n)
    (A B : Set (TotalRepresentation P Z)) (hA : IsCompact A) (hB : IsCompact B) :
    ∃ C : Set PSL2, IsCompact C ∧
      ∀ ρ ∈ A, ∀ τ ∈ B, ρ.val.1 = τ.val.1 → ∀ (a : M.geometricAut) (c : PSL2),
        (∀ w : Deck R.val, ρ.val.2.hom (a.val w) = c * τ.val.2.hom w * c⁻¹) →
        ∃ d : Deck R.val, ρ.val.2.hom d * c ∈ C := by
  classical
  by_cases hi : i ∈ Z
  · obtain ⟨C, hC, hFrame⟩ := actual_total_cusp_peripheral_compact_conjugators P Z M i hi A B hA hB
    exact ⟨C, hC, fun ρ hρ τ hτ _ => hFrame ρ hρ τ hτ⟩
  · exact actual_total_positive_peripheral_compact_conjugators P Z M i hi A B hA hB

/-- On any genuine end-labelled face, the only compact holonomy criterion
left for the actual total marking action is the original deck-word bound. -/
theorem actual_total_peripheral_marking_properlyDiscontinuous_of_compact_words
    (Z : Set (Fin n)) (M : GeometricMarkingGroup P) (i : Fin n)
    [RegularSpace (TotalMarkedClass P Z)]
    (hWords : ∀ (A : Set (TotalRepresentation P Z)) (K : Set PSL2), IsCompact A → IsCompact K →
      {w : Deck R.val | ∃ ρ ∈ A, ρ.val.2.hom w ∈ K}.Finite) :
    letI := actualTotalMarkedAction P Z M
    ProperlyDiscontinuousSMul (MappingClass P M) (TotalMarkedClass P Z) := by
  apply actualTotalMarkedAction_properlyDiscontinuous_of_compact_holonomy_control P Z M ?_ hWords
    (total_peripheral_compact_conjugators P Z M i)
  exact exists_compact_actual_totalMarkedFricke_lift P Z

/-- The original fixed-length version uses the same genuine compact
conjugators as the total face. -/
theorem actual_fixed_peripheral_marking_properlyDiscontinuous_of_compact_words
    (L : Fin n → ℝ) (hL : ∀ k, 0 ≤ L k) (M : GeometricMarkingGroup P) (i : Fin n)
    (hLift : ∀ X : Set (BorderedWP.MarkedClass P L), IsCompact X →
      ∃ A : Set (MarkedRepresentation P L), IsCompact A ∧ X ⊆ toMarkedClass '' A)
    (hWords : ∀ (A : Set (MarkedRepresentation P L)) (K : Set PSL2), IsCompact A → IsCompact K →
      {w : Deck R.val | ∃ ρ ∈ A, ρ.val.hom w ∈ K}.Finite) :
    letI := (actualBorderedInversePrecompositionAction P L M).action
    ProperlyDiscontinuousSMul (MappingClass P M) (BorderedWP.MarkedClass P L) := by
  let Z : Set (Fin n) := {k | L k = 0}
  let L₀ : LengthFace n Z := ⟨L, fun k =>
    ⟨fun hk => hk, fun hk => lt_of_le_of_ne (hL k) (Ne.symm hk)⟩⟩
  let j (ρ : MarkedRepresentation P L) : TotalRepresentation P Z :=
    ⟨(L₀, ρ.val), ρ.property⟩
  have hj : Continuous j := (continuous_const.prodMk continuous_subtype_val).subtype_mk _
  apply actual_bordered_marking_properlyDiscontinuous_of_compact_holonomy_control P L M
    hLift hWords
  intro A B hA hB
  obtain ⟨C, hC, hF⟩ := total_peripheral_compact_conjugators P Z M i (j '' A) (j '' B)
    (hA.image hj) (hB.image hj)
  refine ⟨C, hC, ?_⟩
  intro ρ hρ τ hτ a c hc
  exact hF (j ρ) (mem_image_of_mem j hρ) (j τ) (mem_image_of_mem j hτ) rfl a c hc

/-- The singleton all-zero length face inherits the actual compact-word
bound from its complete finite-area original slice. -/
theorem actual_zero_total_finite_compact_words
    (A : Set (TotalRepresentation P univ)) (K : Set PSL2) (hA : IsCompact A) (hK : IsCompact K) :
    {w : Deck R.val | ∃ ρ ∈ A, ρ.val.2.hom w ∈ K}.Finite := by
  have hZero (ρ : TotalRepresentation P univ) : ρ.val.1.val = fun _ => (0 : ℝ) := by
    funext k
    exact (ρ.val.1.property k).1 (mem_univ k)
  let j (ρ : TotalRepresentation P univ) : MarkedRepresentation P (fun _ => 0) :=
    ⟨ρ.val.2, hZero ρ ▸ ρ.property⟩
  have hj : Continuous j := (continuous_snd.comp continuous_subtype_val).subtype_mk _
  exact (actual_zero_fricke_finite_compact_words P (j '' A) K (hA.image hj) hK).subset
    (fun w ⟨ρ, hρ, hw⟩ => ⟨j ρ, mem_image_of_mem j hρ, hw⟩)

/-- Compact transporter finiteness on the actual all-zero total face with
a labelled cusp. Regularity is supplied by the genuine total chart. -/
theorem actual_zero_total_peripheral_marking_properlyDiscontinuous
    (M : GeometricMarkingGroup P) (i : Fin n) [RegularSpace (TotalMarkedClass P univ)] :
    letI := actualTotalMarkedAction P univ M
    ProperlyDiscontinuousSMul (MappingClass P M) (TotalMarkedClass P univ) :=
  actual_total_peripheral_marking_properlyDiscontinuous_of_compact_words P univ M i
    (actual_zero_total_finite_compact_words P)

/-- With the literal physical FN coordinates, compact transporter
finiteness holds on the original fixed zero slice with a labelled cusp. -/
theorem actual_zero_fixed_peripheral_marking_properlyDiscontinuous
    {g : ℕ} {D : ReferencePants R P g}
    (F : BorderedWP.ClassicalFNCoordinates D (fun _ => 0))
    (M : GeometricMarkingGroup P) (i : Fin n) :
    letI := (actualBorderedInversePrecompositionAction P (fun _ => 0) M).action
    ProperlyDiscontinuousSMul (MappingClass P M) (BorderedWP.MarkedClass P (fun _ => 0)) :=
  actual_fixed_peripheral_marking_properlyDiscontinuous_of_compact_words P (fun _ => 0)
    (fun _ => le_rfl) M i (exists_compact_actual_marked_fricke_lift F)
    (actual_zero_fricke_finite_compact_words P)

end WP.V5.Local.BorderedSource
