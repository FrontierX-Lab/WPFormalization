import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneJetCoefficient

/-! The actual determinant contribution of the successive Cartier jets. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne

open scoped BigOperators
open Matrix

namespace Jets

variable {R A : Type} [CommRing R] [CommRing A] [Algebra R A]
    {d : ℕ} (t : A) (ε : A →ₐ[R] R)

def order (d : ℕ) := ∑ i : Fin d, i.val

theorem determinant (ht : IsLeftRegular t) (hε : ε t = 0)
    (M : Matrix (Fin d) (Fin d) R) (u w : A)
    (h : ∀ j, t ^ d ∣ poly t (fun i => M i j) - t ^ j.val * (w * u ^ j.val)) :
    M.det = ε w ^ d * ε u ^ order d := by
  have hh (j : Fin d) := leading t ε ht hε j (fun i => M i j) _ (h j)
  have hl : M.IsLowerTriangular := fun i j hij => (hh j).1 i hij
  rw [M.det_of_isLowerTriangular hl]
  have hd (i : Fin d) : M i i = ε w * ε u ^ i.val := by
    rw [(hh i).2, map_mul, map_pow]
  simp only [hd, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, Finset.prod_pow_eq_pow_sum, order]

variable {r : ℕ}

theorem extension (ht : IsLeftRegular t) (hε : ε t = 0)
    (B : Matrix (Fin r) (Fin r) R) (M : Matrix (Fin (r + d)) (Fin (r + d)) R)
    (u w : A)
    (hb : ∀ i j : Fin r, M (Fin.castAdd d i) (Fin.castAdd d j) = B i j)
    (hz : ∀ (i : Fin d) (j : Fin r), M (Fin.natAdd r i) (Fin.castAdd d j) = 0)
    (h : ∀ j : Fin d, t ^ d ∣ poly t (fun i : Fin d => M (Fin.natAdd r i) (Fin.natAdd r j)) -
      t ^ j.val * (w * u ^ j.val)) :
    M.det = B.det * (ε w ^ d * ε u ^ order d) := by
  let C : Matrix (Fin r) (Fin d) R := M.submatrix (Fin.castAdd d) (Fin.natAdd r)
  let D : Matrix (Fin d) (Fin d) R := M.submatrix (Fin.natAdd r) (Fin.natAdd r)
  let e : Fin (r + d) ≃ Fin r ⊕ Fin d := finSumFinEquiv.symm
  have hM : Matrix.reindex e e M = Matrix.fromBlocks B C 0 D := by
    ext i j
    cases i <;> cases j
    · exact hb _ _
    · rfl
    · exact hz _ _
    · rfl
  rw [← Matrix.det_reindex_self e M, hM, Matrix.det_fromBlocks_zero₂₁,
    determinant t ε ht hε D u w h]

theorem second_difference (p q : Rˣ) :
    ((q ^ (4 * 4) * p ^ order 4) * (q ^ (2 * 2) * p ^ order 2) *
      (q ^ (3 * 3) * p ^ order 3)⁻¹ ^ 2) = q ^ 2 * p := by
  rw [show order 4 = 6 by decide, show order 3 = 3 by decide, show order 2 = 1 by decide]
  rw [_root_.mul_inv_rev, mul_pow]
  calc
    _ = (q ^ (4 * 4) * q ^ (2 * 2) * (q ^ (3 * 3))⁻¹ ^ 2) *
        (p ^ 6 * p ^ 1 * (p ^ 3)⁻¹ ^ 2) := by
      simp only [mul_assoc, mul_comm, mul_left_comm]
    _ = _ := by congr 1 <;> group

end Jets

end WP.AlgebraicGeometry.MarkedCurves.Deligne
