import Papers.WP.Proof.AlgebraicGeometry.ActualPencilStandardFrame

/-! The two degree-one coordinates cover the complete Proj of any framed pencil. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open HomogeneousLocalization

namespace WP.AlgebraicGeometry.MarkedCurves.PencilGrad

open MvPolynomial

variable {ι : Type} {d : ι → ℕ} {o : ι} {K : Type} [Field K]
    {A : Type} [CommRing A] [Algebra K A] {G : ℕ → Submodule K A}
    {s t : A}
namespace Frame

variable (B : Frame K G s t d o)


variable [GradedAlgebra G]

include B in
theorem cover [Finite ι] : Proj.basicOpen G t ⊔ Proj.basicOpen G s = ⊤ := by
  classical
  let _ := Fintype.ofFinite ι
  apply top_unique
  intro x _
  let p : ProjectiveSpectrum G := x
  let I := p.asHomogeneousIdeal.toIdeal
  change t ∉ I ∨ s ∉ I
  by_contra! h
  apply p.not_irrelevant_le
  rw [HomogeneousIdeal.irrelevant_le]
  intro n hn a ha
  let N := 3 • n
  let y : G N := ⟨a ^ 3, SetLike.pow_mem_graded 3 ha⟩
  apply p.isPrime.mem_of_pow_mem 3
  have hsum := congrArg (G N).subtype ((B.basis N).sum_repr y)
  simp only [map_sum, map_smul, Submodule.subtype_apply] at hsum
  change y.val ∈ I
  rw [← hsum]
  apply Ideal.sum_mem
  intro z _
  rw [Algebra.smul_def, B.apply]
  apply I.mul_mem_left
  by_cases he : z.val.2 = 0
  · apply I.mul_mem_left
    have hd := B.degree z.val.1
    have hN : 3 ≤ N := Nat.le_mul_of_pos_right 3 hn
    exact I.pow_mem_of_mem h.1 _ (by omega)
  · exact I.mul_mem_right _ (I.mul_mem_left _ (I.pow_mem_of_mem h.2 _ (Nat.pos_of_ne_zero he)))

end Frame

end WP.AlgebraicGeometry.MarkedCurves.PencilGrad
