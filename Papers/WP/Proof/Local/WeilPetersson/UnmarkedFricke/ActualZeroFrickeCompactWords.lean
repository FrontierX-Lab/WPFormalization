import Papers.WP.Proof.Local.WeilPetersson.UnmarkedFricke.CofiniteFrickeCompactWords
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualZeroSlice

/-! Compact sets in the original all-zero Fricke slice admit uniformly
finitely many marked words with values in each compact matrix set. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Topology MeasureTheory
open scoped MatrixGroups ENNReal

namespace WP.V5.Local.BorderedSource

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.BorderedWP

/-- A compact parameter family inherits locally finite evaluated words. -/
theorem actual_fricke_family_finite_compact_words_of_local
    {R : CofiniteSurfaceGroup} {n : ℕ} {P : PeripheralSystem R.val n}
    {X : Type*} [TopologicalSpace X] {L : X → Fin n → ℝ} (ρ : ∀ x, MarkedRepresentation P (L x))
    (A : Set X) (K : Set PSL2) (hA : IsCompact A)
    (hNear : ∀ x ∈ A, ∃ U ∈ nhds x, {w : Deck R.val | ∃ y ∈ U, (ρ y).val.hom w ∈ K}.Finite) :
    {w : Deck R.val | ∃ x ∈ A, (ρ x).val.hom w ∈ K}.Finite := by
  classical
  choose U hU hFinite using fun ρ : A => hNear ρ.val ρ.property
  have hCover : A ⊆ ⋃ ρ : A, interior (U ρ) := fun ρ hρ =>
    mem_iUnion.mpr ⟨⟨ρ,hρ⟩,mem_interior_iff_mem_nhds.mpr (hU ⟨ρ,hρ⟩)⟩
  obtain ⟨s,hs⟩ := hA.elim_finite_subcover _ (fun _ => isOpen_interior) hCover
  let W (a : A) := {w : Deck R.val | ∃ σ ∈ U a, (ρ σ).val.hom w ∈ K}
  refine (s.finite_toSet.biUnion fun ρ _ => hFinite ρ).subset ?_
  rintro w ⟨ρ,hρ,hw⟩
  obtain ⟨σ,hσ⟩ := mem_iUnion.mp (hs hρ)
  obtain ⟨hσs,hσU⟩ := mem_iUnion.mp hσ
  change w ∈ ⋃ σ ∈ s, W σ
  exact mem_iUnion.mpr ⟨σ,mem_iUnion.mpr ⟨hσs,ρ,interior_subset hσU,hw⟩⟩

/-- A compact marked family has globally finite sets of compactly evaluated
original words whenever this holds locally at every member. -/
theorem actual_fricke_finite_compact_words_of_local
    {R : CofiniteSurfaceGroup} {n : ℕ} {P : PeripheralSystem R.val n} {L : Fin n → ℝ}
    (A : Set (MarkedRepresentation P L)) (K : Set PSL2) (hA : IsCompact A)
    (hNear : ∀ ρ ∈ A, ∃ U ∈ nhds ρ, {w : Deck R.val | ∃ σ ∈ U, σ.val.hom w ∈ K}.Finite) :
    {w : Deck R.val | ∃ ρ ∈ A, ρ.val.hom w ∈ K}.Finite :=
  actual_fricke_family_finite_compact_words_of_local
    (L := fun _ : MarkedRepresentation P L => L) id A K hA hNear

/-- A compact marked family whose actual complete surfaces all have finite
area meets any compact PSL matrix set in only finitely many marked words. -/
theorem actual_cofinite_fricke_finite_compact_words
    {R : CofiniteSurfaceGroup} {n : ℕ} {P : PeripheralSystem R.val n} {L : Fin n → ℝ}
    (A : Set (MarkedRepresentation P L)) (K : Set PSL2) (hA : IsCompact A) (hK : IsCompact K)
    (hArea : ∀ ρ ∈ A, area (markedImage ρ) univ ≠ ⊤) :
    {w : Deck R.val | ∃ ρ ∈ A, ρ.val.hom w ∈ K}.Finite :=
  actual_fricke_finite_compact_words_of_local A K hA
    (fun ρ hρ => actual_cofinite_fricke_locally_finite_compact_words ρ (hArea ρ hρ) K hK)

/-- The original all-zero physical representation has finite complete
hyperbolic area, using its original finite core and actual end count. -/
theorem actual_zero_fricke_finite_complete_area
    {R : CofiniteSurfaceGroup} {n : ℕ} (P : PeripheralSystem R.val n)
    (ρ : MarkedRepresentation P (fun _ => 0)) : area (markedImage ρ) univ ≠ ⊤ := by
  have hCore := actual_zero_mixed_core_eq_univ P ρ
  have hFinite := ρ.property.core_finite
  unfold convexCoreArea convexCoreRegion at hFinite
  change area (markedImage ρ)
    (Representation.projection _ '' CoreCover.coreDomain (Deck (markedImage ρ))) ≠ ⊤ at hFinite
  rwa [hCore, image_univ_of_surjective (Representation.projection_surjective _)] at hFinite

/-- The compact-word condition for properness holds on the entire original
all-zero length slice. -/
theorem actual_zero_fricke_finite_compact_words
    {R : CofiniteSurfaceGroup} {n : ℕ} (P : PeripheralSystem R.val n)
    (A : Set (MarkedRepresentation P (fun _ => 0))) (K : Set PSL2)
    (hA : IsCompact A) (hK : IsCompact K) :
    {w : Deck R.val | ∃ ρ ∈ A, ρ.val.hom w ∈ K}.Finite :=
  actual_cofinite_fricke_finite_compact_words A K hA hK
    (fun ρ _ => actual_zero_fricke_finite_complete_area P ρ)

end WP.V5.Local.BorderedSource
