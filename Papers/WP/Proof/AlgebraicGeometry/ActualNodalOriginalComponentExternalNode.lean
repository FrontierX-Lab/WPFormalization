import Papers.WP.Proof.AlgebraicGeometry.ActualNormalizedComponentExistsSpecialPoint

/-! An original component of a connected nodal curve with other components
meets another at an original node. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory TopologicalSpace
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K] {X : Scheme.{0}}
    [IsReduced X] [IsNoetherian X] [ConnectedSpace X] (q : X ⟶ Spec (CommRingCat.of K))
    [IsProper q] {n : ℕ} (e : Fin (n + 1) ≃ IrreducibleComponent X)

omit [AlgebraicGeometry.IsReduced X] [AlgebraicGeometry.IsNoetherian X] in
private theorem meetsOther (j : Fin (n + 1)) (hn : 0 < n) :
    ∃ k : Fin (n + 1), j ≠ k ∧ ((e j).val ∩ (e k).val).Nonempty := by
  classical
  by_contra hNo
  have hEmpty (k : Fin (n + 1)) (hk : j ≠ k) : ¬ ((e j).val ∩ (e k).val).Nonempty :=
    fun h => hNo ⟨k, hk, h⟩
  let C : Set X := ⋃ k : {k : Fin (n + 1) // j ≠ k}, (e k).val
  have hClosed : IsClosed C :=
    isClosed_iUnion_of_finite fun k => isClosed_of_mem_irreducibleComponents _ (e k).property
  have hC : C = (e j).valᶜ := by
    ext x
    simp only [C, Set.mem_iUnion, Set.mem_compl_iff, Subtype.exists]
    constructor
    · rintro ⟨k, hk, hxk⟩ hxj
      exact hEmpty k hk ⟨x, hxj, hxk⟩
    · intro hx
      have hAll : x ∈ ⋃₀ irreducibleComponents X := by rw [sUnion_irreducibleComponents]; trivial
      obtain ⟨T, hT, hxT⟩ := hAll
      obtain ⟨k, hk⟩ := e.surjective ⟨T, hT⟩
      have hMem : x ∈ (e k).val := by rwa [hk]
      exact ⟨k, fun h => hx (h.symm ▸ hMem), hMem⟩
  have hOpen : IsOpen (e j).val := by
    rw [hC] at hClosed
    exact isClosed_compl_iff.mp hClosed
  have hWhole := IsClopen.eq_univ
    ⟨isClosed_of_mem_irreducibleComponents _ (e j).property, hOpen⟩ (e j).property.1.nonempty
  let _ : Nontrivial (Fin (n + 1)) := Fin.nontrivial_iff_two_le.mpr (by omega)
  obtain ⟨k, hk⟩ := exists_ne j
  exact hEmpty k hk.symm (by simpa only [hWhole, Set.univ_inter] using (e k).property.1.nonempty)

omit [IsAlgClosed K] in
/-- A component of an original connected nodal curve with at least two
components has an actual node shared with another component. -/
theorem actualNodalOriginalComponent_meetsOther_atOriginalNode (j : Fin (n + 1)) (hn : 0 < n) :
    ∃ k : Fin (n + 1), j ≠ k ∧ ∃ x : X,
      x ∈ (e j).val ∧ x ∈ (e k).val ∧ x ∈ Set.range (actualNodalSingularι q) := by
  obtain ⟨k, hne, x, hx, hy⟩ := meetsOther e j hn
  exact ⟨k, hne, x, hx, hy,
    actualDistinctCurveComponents_inter_subset_singular q e j k hne ⟨hx, hy⟩⟩

end WP.AlgebraicGeometry.MarkedCurves
