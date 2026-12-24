import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualTotalBorderedMarkingAction
import Papers.WP.Proof.Local.WeilPetersson.UnmarkedFricke.CompactMarkingConjugators
import Papers.WP.Proof.External.FiniteAreaFuchsianFiniteGeneration
import Mathlib.Topology.Algebra.ConstMulAction

/-! Compact transporters for the original varying-length action reduce to
compact physical holonomy lifts, genuine deck words, and conjugating frames. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped MatrixGroups

namespace WP.V5.Local.BorderedSource

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Spectral.PantsConjugacyProof

/-- A properness test for the actual total marked quotient. The uniform
conjugating-frame input is only required for pairs with the same original
external lengths, as forced by the actual action. -/
theorem actualTotalMarkedAction_properlyDiscontinuous_of_compact_holonomy_control
    {R : CofiniteSurfaceGroup} {n : ℕ} (P : PeripheralSystem R.val n) (Z : Set (Fin n))
    (M : GeometricMarkingGroup P)
    (hLift : ∀ X : Set (TotalMarkedClass P Z), IsCompact X →
      ∃ A : Set (TotalRepresentation P Z), IsCompact A ∧ X ⊆ Quot.mk (@TotalConjugate R n P Z) '' A)
    (hWords : ∀ (A : Set (TotalRepresentation P Z)) (K : Set PSL2), IsCompact A → IsCompact K →
      {w : Deck R.val | ∃ ρ ∈ A, ρ.val.2.hom w ∈ K}.Finite)
    (hFrames : ∀ (A B : Set (TotalRepresentation P Z)), IsCompact A → IsCompact B →
      ∃ C : Set PSL2, IsCompact C ∧
        ∀ ρ ∈ A, ∀ τ ∈ B, ρ.val.1 = τ.val.1 → ∀ (a : M.geometricAut) (c : PSL2),
          (∀ w : Deck R.val, ρ.val.2.hom (a.val w) = c * τ.val.2.hom w * c⁻¹) →
          ∃ d : Deck R.val, ρ.val.2.hom d * c ∈ C) :
    letI := actualTotalMarkedAction P Z M
    ProperlyDiscontinuousSMul (MappingClass P M) (TotalMarkedClass P Z) := by
  classical
  let : MulAction (MappingClass P M) (TotalMarkedClass P Z) := actualTotalMarkedAction P Z M
  let : M.inner.Normal := M.inner_normal
  let : Group.FG (Deck R.val) := (Group.fg_iff_subgroup_fg _).mpr
    (WP.V5.Local.ConformalWitness.OrdinaryFiniteAreaFG.finite_area_finitelyGenerated
      R.val R.property.2)
  refine ⟨fun {K T} hK hT => ?_⟩
  obtain ⟨A, hA, hKA⟩ := hLift K hK
  obtain ⟨B, hB, hTB⟩ := hLift T hT
  obtain ⟨C, hC, hFrame⟩ := hFrames A B hA hB
  let W : Set (MulAut (Deck R.val)) := {a | ∃ ρ ∈ A, ∃ τ ∈ B, ∃ c ∈ C,
    ∀ w : Deck R.val, ρ.val.2.hom (a w) = c * τ.val.2.hom w * c⁻¹}
  have hW : W.Finite := finite_automorphisms_of_compact_conjugating_frames
    (fun ρ : TotalRepresentation P Z => ρ.val.2.hom)
    (fun τ : TotalRepresentation P Z => τ.val.2.hom)
    A B C hB hC (fun w => ((continuous_representation_evaluation R w).comp
      (continuous_snd.comp continuous_subtype_val)).continuousOn) (fun Q hQ => hWords A Q hA hQ)
  let W' : Set M.geometricAut := Subtype.val ⁻¹' W
  have hW' : W'.Finite := hW.preimage Subtype.val_injective.injOn
  have hS : Function.Surjective (mappingClassOf P M) := QuotientGroup.mk'_surjective M.inner
  refine (hW'.image fun a => (mappingClassOf P M a)⁻¹).subset ?_
  intro a ha
  obtain ⟨y, ⟨x, hx, hxy⟩, hy⟩ := ha
  obtain ⟨ρ, hρ, rfl⟩ := hKA hx
  obtain ⟨τ, hτ, rfl⟩ := hTB hy
  obtain ⟨b, rfl⟩ := hS a
  change actualTotalMarkedMove P Z M (mappingClassOf P M b) (Quot.mk _ ρ) = Quot.mk _ τ at hxy
  rw [actualTotalMarkedMove_on_representatives P Z M b ρ] at hxy
  obtain ⟨hLength, c, hc⟩ := (totalMarkedClass_rep_eq_iff P Z _ _).mp hxy
  have hEq (w : Deck R.val) :
      ρ.val.2.hom ((b⁻¹ : M.geometricAut).val w) = c * τ.val.2.hom w * c⁻¹ := by
    rw [hc w]
    change ρ.val.2.hom (b.val.symm w) = c * (c⁻¹ * ρ.val.2.hom (b.val.symm w) * c) * c⁻¹
    group
  obtain ⟨d, hd⟩ := hFrame ρ hρ τ hτ hLength b⁻¹ c hEq
  let j : M.geometricAut := ⟨MulAut.conj d, M.all_inner d⟩
  have hj : mappingClassOf P M j = 1 :=
    (QuotientGroup.eq_one_iff j).mpr ((M.inner_mem j).mpr ⟨d, rfl⟩)
  refine ⟨j * b⁻¹, ⟨ρ, hρ, τ, hτ, ρ.val.2.hom d * c, hd, ?_⟩, ?_⟩
  · intro w
    change ρ.val.2.hom (d * ((b⁻¹ : M.geometricAut).val w) * d⁻¹) =
      (ρ.val.2.hom d * c) * τ.val.2.hom w * (ρ.val.2.hom d * c)⁻¹
    rw [map_mul, map_mul, map_inv, hEq]
    group
  · change (mappingClassOf P M (j * b⁻¹))⁻¹ = mappingClassOf P M b
    rw [map_mul, map_inv, hj, one_mul, inv_inv]

end WP.V5.Local.BorderedSource
