import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneProjectionBasis

/-! Universal basis criterion for projected columns on a determinant open. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.AlgebraicGeometry.MarkedCurves.ArbitraryLogarithmic

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne

open Matrix Module Submodule
variable {R T K : Type} [CommRing R] [CommRing T] [Field K] {r : ℕ}

abbrev Active (f : Fin r → Bool × Fin r) := {i // (f i).1 = true}

variable {V : Type} [AddCommGroup V] [Module T V]
    {E : Matrix (Fin r) (Fin r) T} (hE : E * E = E) (u : Fin r → V)
    (hu : ∀ t : Fin r → T, (∑ i, t i • u i) = 0 ↔ E *ᵥ t = 0)

include hE hu in
theorem projected_columns (f : Fin r → Bool × Fin r) (hf : IsUnit (splitMatrix E f)) :
    let w := fun i : Active f => u (f i.val).2
    LinearIndependent T w ∧ Submodule.span T (Set.range w) =
      Submodule.span T (Set.range u) := by
  classical
  let L := Fintype.linearCombination T u
  let D := splitMatrix E f
  let w := fun i : Active f => u (f i.val).2
  have hL (x : Fin r → T) : L x = 0 ↔ E.mulVecLin x = 0 := by
    rw [show L = Fintype.linearCombination T u from rfl, Fintype.linearCombination_apply]
    exact hu x
  have hfull (j : Fin r) : E.mulVecLin (E.col j) = E.col j := by
    rw [mulVecLin_apply, ← mulVec_single_one, mulVec_mulVec, hE]
  have hzero (j : Fin r) : L ((1 - E).col j) = 0 := by
    rw [hL, mulVecLin_apply, ← mulVec_single_one, mulVec_mulVec, mul_sub, mul_one, hE,
      sub_self, zero_mulVec]
  have hread (j : Fin r) : L (E.col j) = u j := by
    have e := hzero j
    rw [← mulVec_single_one, sub_mulVec, one_mulVec, mulVec_single_one, map_sub] at e
    rw [← sub_eq_zero.mp e, show L = Fintype.linearCombination T u from rfl,
      Fintype.linearCombination_apply_single, one_smul]
  have he (a : Active f) : D.col a.val = E.col (f a.val).2 := by
    change splitColumn E (f a.val) = _
    rw [splitColumn, ite_eq_left a.property]
  constructor
  · refine Fintype.linearIndependent_iff.mpr ?_
    intro c hc
    have hv : E.mulVecLin (∑ i : Active f, c i • D.col i.val) = 0 := by
      rw [← hL, map_sum]
      simpa only [map_smul, he, hread] using hc
    rw [map_sum] at hv
    have hi := (Matrix.linearIndependent_cols_of_isUnit hf).comp
      (fun a : Active f => a.val) Subtype.val_injective
    apply Fintype.linearIndependent_iff.mp hi c
    change ∑ i : Active f, c i • D.col i.val = 0
    simpa only [map_smul, he, hfull] using hv
  · refine le_antisymm (Submodule.span_mono ?_) ?_
    · rintro _ ⟨a,rfl⟩
      exact Set.mem_range_self _
    have hsp : Submodule.span T (Set.range D.col) = ⊤ := by
      rw [← Matrix.range_mulVecLin, LinearMap.range_eq_top]
      exact Matrix.mulVec_surjective_iff_isUnit.mpr hf
    rw [← Fintype.range_linearCombination, LinearMap.range_le_iff_comap, ← top_le_iff, ← hsp]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨j,rfl⟩
    change L (splitColumn E (f j)) ∈ Submodule.span T (Set.range w)
    rw [splitColumn]
    split
    · rename_i hj
      rw [hread]
      exact Submodule.subset_span ⟨⟨j,hj⟩,rfl⟩
    rw [hzero]
    exact zero_mem _

end WP.AlgebraicGeometry.MarkedCurves.Deligne
