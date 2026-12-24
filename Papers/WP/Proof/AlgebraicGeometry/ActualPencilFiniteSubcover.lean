import Papers.WP.Proof.AlgebraicGeometry.ActualPencilCompactParameters

/-! One finite subfamily for each quasi-compact parameter model. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Module
open WP.Geometry.Prestable TopologicalSpace
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves.PencilSlice

open StableMarkedFamilyOver
local notation "K" => Spec (CommRingCat.of ℂ)
variable {g n : ℕ}

variable {ι : Type} {Y : ι → Model g n}
    (h : ∀ {T : Scheme.{0}} (q : T ⟶ K) (D : StableMarkedCurveFamily T g n), AtlasAt Y q D)

include h in
theorem finite_selection {T : Scheme.{0}} (q : T ⟶ K) [CompactSpace T]
    (D : StableMarkedCurveFamily T g n) :
    ∃ s : Finset ι, ∀ {J : Type} (a : J → ι), (↑s : Set ι) ⊆ Set.range a →
      AtlasAt (fun j => Y (a j)) q D := by
  classical
  obtain ⟨P, C, hu, he, hv⟩ := h q D
  obtain ⟨s, hs⟩ := (isCompact_univ (X := T)).elim_finite_subcover
    (fun i => Set.range (C i).left) (fun i => (C i).left.isOpenMap.isOpen_range)
    (fun x _ => Set.mem_iUnion.mpr (hv x))
  refine ⟨s, fun {J} a ha => ⟨_, fun j => C (a j), fun j => hu _, fun j => he _, ?_⟩⟩
  intro x
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hs (Set.mem_univ x))
  obtain ⟨e, z, hz⟩ := Set.mem_iUnion.mp hi
  obtain ⟨j, rfl⟩ := ha e
  exact ⟨j, z, hz⟩

end WP.AlgebraicGeometry.MarkedCurves.PencilSlice
