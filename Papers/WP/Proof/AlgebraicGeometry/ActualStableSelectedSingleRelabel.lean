import Papers.WP.Proof.AlgebraicGeometry.ActualStableSelectedRelabel
import Papers.WP.Proof.AlgebraicGeometry.ActualStableSelectedSingleChart

/-! Classification by a single chart with an arbitrary ordered list of retained labels. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves.SelectedChart

open StableMarkedFamilyOver NodalFreshMark

private abbrev U := Spec (CommRingCat.of ℂ)
private abbrev M (g n : ℕ) := StableMarkedFamilyOver U g n

variable {g n m : ℕ} {ι : Type}

namespace Single

variable {i j : Fin m ↪ Fin n} {Y : M g n}

theorem relabel (h : Single i Y) (σ : Equiv.Perm (Fin n)) (e : ∀ k, σ (j k) = i k) :
    Single j (SelectedChart.relabel Y σ) := by
  refine ⟨h.presented,stable_relabel σ e h.stable,?_⟩
  intro T q D hx
  obtain ⟨P,C,hc,he⟩ := h.classify q (relabelStableFamily D σ.symm) (stable_undo σ e hx)
  exact ⟨P,relabelSpan σ C,universal_relabelSpan σ C hc,he⟩

theorem any (h : Single i Y) (j : Fin m ↪ Fin n) :
    ∃ Z : M g n, Single j Z := by
  obtain ⟨σ,e⟩ := exists_perm i j
  exact ⟨_,h.relabel σ e⟩

/-- Any ordered selection gives a single representing chart after adjoining
the remaining smooth disjoint marks. -/
theorem iterate_any (h : Single (Function.Embedding.refl _) Y) (j : Fin n ↪ Fin m) :
    ∃ Z : M g m, Single j Z := by
  have hn : n ≤ m := by simpa using Fintype.card_le_of_injective _ j.injective
  obtain ⟨Z,hZ⟩ := h.iterate hn
  exact hZ.any j

end Single

end WP.AlgebraicGeometry.MarkedCurves.SelectedChart
