import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreEnumerate

/-! Countably many full open charts with disjoint measurable supports for their weights. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MeasureTheory Filter WP.Geometry.Cohomology
open scoped ENNReal NNReal Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Collision
open WP.External.TopPairing Pieces

namespace FibrePatch
open Forget


namespace Patch

variable {e : ℕ} {s : Set (RealModel e)}

theorem local_cover {G : Set (RealModel e) → Prop} (h₀ : G ∅)
    (hl : ∀ x ∈ s, ∃ U ∈ 𝓝 x, G U) (hmono : ∀ U V, V ⊆ U → G U → G V) :
    ∃ W : ℕ → Set (RealModel e), (∀ n, MeasurableSet (W n)) ∧ (∀ n, G (W n)) ∧
      s ⊆ ⋃ n, W n ∧ Pairwise (Function.onFun Disjoint W) := by
  classical
  by_cases h : s.Nonempty
  case neg =>
    rw [Set.not_nonempty_iff_eq_empty.mp h]
    exact ⟨fun _ => ∅,fun _ => MeasurableSet.empty,fun _ => h₀,Set.empty_subset _,
      fun _ _ _ => Set.disjoint_left.mpr (fun _ he => he.elim)⟩
  choose U hu hg using fun x : s => hl x x.property
  let V (x : s) := (Subtype.val : s → RealModel e) ⁻¹' interior (U x)
  have hv : (Set.univ : Set s) ⊆ ⋃ i, V i :=
    fun x _ => Set.mem_iUnion.mpr ⟨x,mem_interior_iff_mem_nhds.mpr (hu x)⟩
  obtain ⟨t,ht,hc⟩ := isLindelof_univ.elim_countable_subcover V
    (fun _ => isOpen_interior.preimage continuous_subtype_val) hv
  have hn : t.Nonempty := by
    obtain ⟨x,hx⟩ := h
    obtain ⟨y,hy,_⟩ := Set.mem_iUnion₂.mp (hc (Set.mem_univ (⟨x,hx⟩ : s)))
    exact ⟨y,hy⟩
  obtain ⟨f,rfl⟩ := ht.exists_eq_range hn
  let A (n : ℕ) := interior (U (f n))
  refine ⟨disjointed A,MeasurableSet.disjointed (fun _ => isOpen_interior.measurableSet),
    fun n => hmono _ _ ((disjointed_subset A n).trans interior_subset) (hg (f n)),
    ?_,disjoint_disjointed _⟩
  rw [iUnion_disjointed]
  intro x hx
  obtain ⟨y,⟨n,rfl⟩,hy⟩ := Set.mem_iUnion₂.mp (hc (Set.mem_univ (⟨x,hx⟩ : s)))
  exact Set.mem_iUnion.mpr ⟨n,hy⟩

end Patch

end FibrePatch

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Collision
