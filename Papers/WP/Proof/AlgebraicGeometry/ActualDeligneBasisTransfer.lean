import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneColumnMatrix

/-! Transport a full basis through two inverse matrices of coefficients. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne

variable {R A : Type} [CommRing R] [CommRing A] [Algebra R A] {r s : ℕ}
    {x : Fin r → A} {y : Fin s → A} {M : Matrix (Fin s) (Fin r) R}
    {N : Matrix (Fin r) (Fin s) R}

theorem Records.le_span (h : Records x y (RingHom.id A) M) :
    Submodule.span R (Set.range x) ≤ Submodule.span R (Set.range y) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨j,rfl⟩
  rw [show x j = ∑ i, M i j • y i from h j]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span
    (Set.mem_range_self _))

theorem Records.independent (h : Records x y (RingHom.id A) M)
    (hy : LinearIndependent R y) (he : N * M = 1) : LinearIndependent R x := by
  have hv (i : Fin r) : x i = ∑ k, M k i • y k := h i
  apply Fintype.linearIndependent_iff.mpr
  intro w hw i
  have hz : ∑ j, (M.mulVec w) j • y j = 0 := by
    simp only [Matrix.mulVec, dotProduct, Finset.sum_smul]
    rw [Finset.sum_comm, ← hw]
    simp only [hv, Finset.smul_sum, mul_smul, smul_comm (M _ _) (w _)]
  have hzero : M.mulVec w = 0 := funext (Fintype.linearIndependent_iff.mp hy _ hz)
  have h' := congrArg (Matrix.mulVec N) hzero
  rw [Matrix.mulVec_mulVec, he, Matrix.one_mulVec, Matrix.mulVec_zero] at h'
  exact congrFun h' i

end WP.AlgebraicGeometry.MarkedCurves.Deligne
