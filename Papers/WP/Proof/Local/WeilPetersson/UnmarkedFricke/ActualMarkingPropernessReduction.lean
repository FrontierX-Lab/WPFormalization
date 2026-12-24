import Papers.WP.Proof.Local.WeilPetersson.UnmarkedFricke.CompactMarkingConjugators
import Papers.WP.Proof.Local.WeilPetersson.RawFricke.RepresentationTopology
import Papers.WP.Proof.External.FiniteAreaFuchsianFiniteGeneration
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualBorderedMarkingAction
import Papers.WP.Proof.Spectral.Huang.PantsConjugacy.MarkedConjugacy
import Mathlib.Topology.Algebra.ConstMulAction

/-! The compact-set criterion for the original fixed-length geometric marking
action uses the actual representation family and the actual inner quotient. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped MatrixGroups

namespace WP.V5.Local.BorderedWP

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource WP.V5.Spectral.PantsConjugacyProof

/-- If compact marked sets lift to compact sets of holonomies, common deck
words are finite on compact matrix sets, and actual conjugating frames can
be normalized by the target deck group, the actual marking action is proper. -/
theorem actual_bordered_marking_properlyDiscontinuous_of_compact_holonomy_control
    {R : CofiniteSurfaceGroup} {n : ℕ} (P : PeripheralSystem R.val n)
    (L : Fin n → ℝ) (M : GeometricMarkingGroup P)
    (hLift : ∀ X : Set (MarkedClass P L), IsCompact X →
      ∃ A : Set (MarkedRepresentation P L), IsCompact A ∧ X ⊆ toMarkedClass '' A)
    (hWords : ∀ (A : Set (MarkedRepresentation P L)) (K : Set PSL2), IsCompact A → IsCompact K →
      {w : Deck R.val | ∃ ρ ∈ A, ρ.val.hom w ∈ K}.Finite)
    (hFrames : ∀ (A B : Set (MarkedRepresentation P L)), IsCompact A → IsCompact B →
      ∃ C : Set PSL2, IsCompact C ∧
        ∀ ρ ∈ A, ∀ τ ∈ B, ∀ (a : M.geometricAut) (c : PSL2),
          (∀ w : Deck R.val, ρ.val.hom (a.val w) = c * τ.val.hom w * c⁻¹) →
          ∃ d : Deck R.val, ρ.val.hom d * c ∈ C) :
    letI := (actualBorderedInversePrecompositionAction P L M).action
    ProperlyDiscontinuousSMul (MappingClass P M) (MarkedClass P L) := by
  classical
  let E := actualBorderedInversePrecompositionAction P L M
  let : MulAction (MappingClass P M) (MarkedClass P L) := E.action
  let : M.inner.Normal := M.inner_normal
  let : Group.FG (Deck R.val) := (Group.fg_iff_subgroup_fg _).mpr
    (WP.V5.Local.ConformalWitness.OrdinaryFiniteAreaFG.finite_area_finitelyGenerated
      R.val R.property.2)
  refine ⟨fun {K T} hK hT => ?_⟩
  obtain ⟨A,hA,hKA⟩ := hLift K hK
  obtain ⟨B,hB,hTB⟩ := hLift T hT
  obtain ⟨C,hC,hFrame⟩ := hFrames A B hA hB
  let W : Set (MulAut (Deck R.val)) := {a | ∃ ρ ∈ A, ∃ τ ∈ B, ∃ c ∈ C,
    ∀ w : Deck R.val, ρ.val.hom (a w) = c * τ.val.hom w * c⁻¹}
  have hW : W.Finite := finite_automorphisms_of_compact_conjugating_frames
    (fun ρ : MarkedRepresentation P L => ρ.val.hom) (fun τ : MarkedRepresentation P L => τ.val.hom)
    A B C hB hC
    (fun w => ((continuous_representation_evaluation R w).comp continuous_subtype_val).continuousOn)
    (fun Q hQ => hWords A Q hA hQ)
  let W' : Set M.geometricAut := Subtype.val ⁻¹' W
  have hW' : W'.Finite := hW.preimage Subtype.val_injective.injOn
  have hS : Function.Surjective (mappingClassOf P M) := QuotientGroup.mk'_surjective M.inner
  refine (hW'.image fun a => (mappingClassOf P M a)⁻¹).subset ?_
  intro a ha
  obtain ⟨y,⟨x,hx,hxy⟩,hy⟩ := ha
  obtain ⟨ρ,hρ,rfl⟩ := hKA hx
  obtain ⟨τ,hτ,rfl⟩ := hTB hy
  obtain ⟨b,rfl⟩ := hS a
  let σ : MarkedRepresentation P L := ⟨precompose P L b ρ,E.admissible b ρ⟩
  have hσ : toMarkedClass σ = toMarkedClass τ :=
    (E.on_representatives b ρ).symm.trans hxy
  obtain ⟨c,hc⟩ := conjugate_of_marked_class_eq σ τ hσ
  have hEq (w : Deck R.val) : ρ.val.hom ((b⁻¹ : M.geometricAut).val w) = c * τ.val.hom w * c⁻¹ := by
    rw [hc w]
    change ρ.val.hom (b.val.symm w) = c * (c⁻¹ * ρ.val.hom (b.val.symm w) * c) * c⁻¹
    group
  obtain ⟨d,hd⟩ := hFrame ρ hρ τ hτ b⁻¹ c hEq
  let j : M.geometricAut := ⟨MulAut.conj d,M.all_inner d⟩
  have hj : mappingClassOf P M j = 1 :=
    (QuotientGroup.eq_one_iff j).mpr ((M.inner_mem j).mpr ⟨d,rfl⟩)
  refine ⟨j*b⁻¹,⟨ρ,hρ,τ,hτ,ρ.val.hom d * c,hd,?_⟩,?_⟩
  · intro w
    change ρ.val.hom (d * ((b⁻¹ : M.geometricAut).val w) * d⁻¹) =
      (ρ.val.hom d * c) * τ.val.hom w * (ρ.val.hom d * c)⁻¹
    rw [map_mul,map_mul,map_inv,hEq]
    group
  · change (mappingClassOf P M (j*b⁻¹))⁻¹ = mappingClassOf P M b
    rw [map_mul,map_inv,hj,one_mul,inv_inv]

end WP.V5.Local.BorderedWP
