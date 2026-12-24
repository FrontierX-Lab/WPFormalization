import Papers.WP.Proof.Local.WeilPetersson.UnmarkedFricke.FrickeCoreGeometricLimit
import Papers.WP.Proof.Local.WeilPetersson.UnmarkedFricke.ActualZeroFrickeCompactWords
import Papers.WP.Proof.Local.BorderedSource.TotalFaces

/-! The original variable-length Fricke face has the same geometric-limit
control and the same finite sets of compactly evaluated labelled words. -/

noncomputable section
set_option autoImplicit false

open Set Filter Topology
open scoped MatrixGroups

namespace WP.V5.Local.BorderedSource

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.BorderedWP

variable {R : CofiniteSurfaceGroup} {n : ℕ} (P : PeripheralSystem R.val n) (Z : Set (Fin n))

private abbrev totalWordLength (ρ : TotalRepresentation P Z) : Fin n → ℝ := ρ.val.1.val

private def totalWordMarkedRepresentation (ρ : TotalRepresentation P Z) :
    MarkedRepresentation P (totalWordLength P Z ρ) := ⟨ρ.val.2,ρ.property⟩

private theorem continuous_totalWordLength : Continuous (totalWordLength P Z) :=
  continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)

private theorem continuous_totalWordMarkedRepresentation :
    Continuous (fun ρ => (totalWordMarkedRepresentation P Z ρ).val) :=
  continuous_snd.comp continuous_subtype_val

/-- The exact geometric limit along the original varying face consists of
precisely the deck words of the limiting marked representation. -/
theorem actual_total_fricke_geometric_limit_eq_range {I : Type*} (l : Filter I) [l.NeBot]
    (ρ : I → TotalRepresentation P Z) (ρ₀ : TotalRepresentation P Z) (hρ : Tendsto ρ l (𝓝 ρ₀)) :
    frickeFamilyGeometricLimitSubgroup l (fun i => (ρ i).val.2) = ρ₀.val.2.hom.range :=
  fricke_family_geometric_limit_eq_actual_range (totalWordMarkedRepresentation P Z)
    (continuous_totalWordMarkedRepresentation P Z) (continuous_totalWordLength P Z) l ρ ρ₀ hρ

/-- The compact-word input for properness holds on every entire actual
varying-length face of the original Fricke representation space. -/
theorem actual_total_fricke_finite_compact_words
    (A : Set (TotalRepresentation P Z)) (K : Set PSL2) (hA : IsCompact A) (hK : IsCompact K) :
    {w : Deck R.val | ∃ ρ ∈ A, ρ.val.2.hom w ∈ K}.Finite :=
  actual_fricke_family_finite_compact_words_of_local (totalWordMarkedRepresentation P Z) A K hA
    (fun ρ _ => actual_fricke_family_locally_finite_compact_words_of_geometric_limit
      (totalWordMarkedRepresentation P Z) (continuous_totalWordMarkedRepresentation P Z) ρ K hK
      (fun F _ hF => actual_total_fricke_geometric_limit_eq_range P Z F id ρ hF))

end WP.V5.Local.BorderedSource
