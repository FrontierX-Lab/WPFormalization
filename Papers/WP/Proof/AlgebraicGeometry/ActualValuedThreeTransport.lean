import Papers.WP.Proof.AlgebraicGeometry.ActualValuedThreeLift

/-! Transport special points between two schemes sharing an open chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial TopologicalSpace
open WP.Geometry WP.AlgebraicGeometry.UniversalSmoothing
open scoped WP.Geometry.RelativeP1 WP.AlgebraicGeometry.UniversalSmoothing.BaseChange
  WP.AlgebraicGeometry.UniversalSmoothing.ActualOverlaps

namespace WP.AlgebraicGeometry.MarkedCurves.SepTree

namespace Triples

open Topology

variable {U C Y I : Type} [TopologicalSpace U] [TopologicalSpace C] [TopologicalSpace Y]
  [QuasiSober C] [QuasiSober Y] {a : U → C} {j : U → Y} {E : Set C}

omit [QuasiSober Y] in
theorem trace_irreducible (ha : IsOpenEmbedding a) (hE : E ∈ irreducibleComponents C)
    {x : U} (hx : a x ∈ E) : IsIrreducible (a ⁻¹' E) := by
  have hg := hE.1.isGenericPoint_genericPoint (isClosed_of_mem_irreducibleComponents E hE)
  obtain ⟨y, hy⟩ := (hg.mem_open_set_iff ha.isOpen_range).mpr ⟨a x, hx, x, rfl⟩
  have he : closure ({y} : Set U) = a ⁻¹' E := by
    rw [ha.isEmbedding.closure_eq_preimage_closure_image, Set.image_singleton, hy, hg.def]
  rw [← he]
  exact isIrreducible_singleton.closure

omit [QuasiSober Y] in
theorem trace_subset (ha : IsOpenEmbedding a) (hE : E ∈ irreducibleComponents C)
    {x : U} (hx : a x ∈ E) {S : Set C} (hS : IsClosed S) (h : a ⁻¹' E ⊆ a ⁻¹' S) : E ⊆ S := by
  have hg := hE.1.isGenericPoint_genericPoint (isClosed_of_mem_irreducibleComponents E hE)
  obtain ⟨y, hy⟩ := (hg.mem_open_set_iff ha.isOpen_range).mpr ⟨a x, hx, x, rfl⟩
  exact (hg.mem_closed_set_iff hS).mp (hy ▸ (show a y ∈ S from h (show a y ∈ E by
    rw [hy]
    exact hg.mem)))

theorem move (ha : IsOpenEmbedding a) (hj : IsOpenEmbedding j)
    (hE : E ∈ irreducibleComponents C) {x : U} (hx : a x ∈ E) :
    ∃ Z ∈ irreducibleComponents Y, ∀ u, a u ∈ E ↔ j u ∈ Z := by
  obtain ⟨Z, hZ, hs⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible _
    ((trace_irreducible ha hE hx).image j hj.continuous.continuousOn)
  have hx' : j x ∈ Z := hs ⟨x, hx, rfl⟩
  let T := closure (a '' (j ⁻¹' Z))
  have ht : IsIrreducible T :=
    ((trace_irreducible hj hZ hx').image a ha.continuous.continuousOn).closure
  have hes : E ⊆ T := trace_subset ha hE hx isClosed_closure
    (fun u hu => subset_closure ⟨u, hs ⟨u, hu, rfl⟩, rfl⟩)
  exact ⟨Z, hZ, fun u => ⟨fun hu => hs ⟨u, hu, rfl⟩,
    fun hu => hE.2 ht hes (subset_closure ⟨u, hu, rfl⟩)⟩⟩

omit [QuasiSober Y] in
theorem three_points {w : I → Y} {Z : Set Y} {i k : I} {b : Y}
    (hi : w i ∈ Z) (hk : w k ∈ Z) (hb : Special w Z b)
    (hi' : w i ≠ b) (hk' : w k ≠ b) (hne : w i ≠ w k) : Triple w Z := by
  refine ⟨![w i, w k, b], ?_, ?_⟩
  · intro p q hpq
    fin_cases p <;> fin_cases q <;> simp_all
  intro r
  fin_cases r
  · exact ⟨hi, Or.inl ⟨i, rfl⟩⟩
  · exact ⟨hk, Or.inl ⟨k, rfl⟩⟩
  · exact hb

/-- Two affine marks plus the intersection with a different component give a
triple on the ambient component containing the entire trace of the tail. -/
theorem tail (ha : IsOpenEmbedding a) (hj : IsOpenEmbedding j)
    (hE : E ∈ irreducibleComponents C) {w : I → Y} {i k : I} {u v b : U} {W : Set C}
    (hW : W ∈ irreducibleComponents C)
    (hb : a b ∈ E) (hb' : a b ∈ W)
    (hu : a u ∈ E) (hv : a v ∈ E) (he : a u ≠ a v)
    (hu' : a u ∉ W) (hv' : a v ∉ W) (hi : j u = w i) (hk : j v = w k) :
    ∃ Z ∈ irreducibleComponents Y, Triple w Z ∧ ∀ t, a t ∈ E → j t ∈ Z := by
  obtain ⟨Z, hZ, h₁⟩ := move ha hj hE hb
  obtain ⟨T, hT, h₂⟩ := move ha hj hW hb'
  have ht : T ≠ Z := by
    intro h
    exact hu' ((h₂ u).mpr (h.symm ▸ (h₁ u).mp hu))
  have hc : Special w Z (j b) :=
    ⟨(h₁ b).mp hb, Or.inr ⟨T, hT, ht, (h₂ b).mp hb'⟩⟩
  have hj' := hj.isEmbedding.injective
  refine ⟨Z, hZ, three_points (i := i) (k := k) ?_ ?_ hc ?_ ?_ ?_, fun t => (h₁ t).mp⟩
  · exact hi ▸ (h₁ u).mp hu
  · exact hk ▸ (h₁ v).mp hv
  · rw [← hi]
    exact fun h => hu' ((hj' h).symm ▸ hb')
  · rw [← hk]
    exact fun h => hv' ((hj' h).symm ▸ hb')
  rw [← hi, ← hk]
  exact fun h => he (congrArg a (hj' h))

end Triples

end WP.AlgebraicGeometry.MarkedCurves.SepTree
