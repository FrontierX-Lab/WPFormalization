import Papers.WP.Proof.AlgebraicGeometry.ActualPencilPolynomialIndependence

/-! Recovering the multiplication coefficients from a framed algebra. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.PencilGrad

open MvPolynomial

variable {ι : Type} {d : ι → ℕ} {o : ι} {K : Type} [Field K]
    {A : Type} [CommRing A] [Algebra K A] {G : ℕ → Submodule K A}
    {s t : A}
namespace Frame

variable (B : Frame K G s t d o)


variable [GradedAlgebra G]

def table : Table d K := fun z =>
  (B.basis (d z.1.1 + d z.1.2)).repr
    ⟨B.v z.1.1 * B.v z.1.2, SetLike.mul_mem_graded (B.mem _) (B.mem _)⟩ z.2

open Table

variable [Fintype ι] [DecidableEq ι]

theorem products (i j : ι) :
    ∑ k, evalPair s t (entry B.table i j k) * B.v k = B.v i * B.v j := by
  let x : G (d i + d j) := ⟨B.v i * B.v j, SetLike.mul_mem_graded (B.mem _) (B.mem _)⟩
  have h := congrArg (G (d i + d j)).subtype ((B.basis _).sum_repr x)
  rw [map_sum] at h
  refine Eq.trans ?_ h
  simp only [entry, map_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.sum_eq_single z.val.1]
  · rw [ite_eq_left rfl, map_smul, Submodule.subtype_apply, B.apply]
    simp only [evalPair, map_mul, map_pow, aeval_C, aeval_X, Bool.false_eq_true,
      ↓reduceIte, Algebra.smul_def]
    change algebraMap K A ((B.basis _).repr x z) * s ^ z.val.2 *
        t ^ (d i + d j - (d z.val.1 + z.val.2)) * B.v z.val.1 = _
    ac_rfl
  · exact fun b _ hb => by rw [ite_eq_right (Ne.symm hb), map_zero, zero_mul]
  · simp

omit [DecidableEq ι] in
theorem detects (p q : ι → MvPolynomial Bool K)
    (h : ∑ i, evalPair s t (p i) * B.v i = ∑ i, evalPair s t (q i) * B.v i)
    (i : ι) : p i = q i := by
  apply sub_eq_zero.mp
  apply B.separates (fun j => p j - q j) _ i
  simp only [map_sub, sub_mul, Finset.sum_sub_distrib, h, sub_self]

theorem entry_comm (i j k : ι) : entry B.table i j k = entry B.table j i k :=
  B.detects (entry B.table i j) (entry B.table j i) (by rw [B.products, B.products, mul_comm]) k

end Frame

end WP.AlgebraicGeometry.MarkedCurves.PencilGrad
