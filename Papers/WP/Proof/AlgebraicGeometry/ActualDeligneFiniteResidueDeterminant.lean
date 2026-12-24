import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneLogarithmicPairing

/-! The determinant of an extension by restrictions to disjoint rational sections. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.AlgebraicGeometry.MarkedCurves.ArbitraryLogarithmic

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.Symbol

variable {R : Type} [CommRing R] {r k : ℕ} {V : Type} [AddCommGroup V] [Module R V]

/-- Evaluate a column in a frame adapted to the restriction to a split divisor. -/
theorem residue_column (v : Fin (r + k) → V) (L : Fin k → V →ₗ[R] R)
    (hz : ∀ i j, L i (v (Fin.castAdd k j)) = 0)
    (hu : ∀ i j, L i (v (Fin.natAdd r j)) = if i = j then 1 else 0)
    (w : Fin (r + k) → R) (i : Fin k) :
    L i (∑ j, w j • v j) = w (Fin.natAdd r i) := by
  rw [Fin.sum_univ_add, map_add, map_sum, map_sum]
  simp [map_smul, hz, hu, smul_eq_mul, mul_ite]

/-- The determinant of the part inside the ideal of a divisor is multiplied by
the product of the frame changes on its geometric points. -/
theorem residue_det (v : Fin (r + k) → V) (hv : LinearIndependent R v)
    (L : Fin k → V →ₗ[R] R)
    (hz : ∀ i j, L i (v (Fin.castAdd k j)) = 0)
    (hu : ∀ i j, L i (v (Fin.natAdd r j)) = if i = j then 1 else 0)
    (M : Matrix (Fin (r + k)) (Fin (r + k)) R) (B : Matrix (Fin r) (Fin r) R)
    (c : R) (u : Fin k → R) (m : ℕ)
    (hb : ∀ j : Fin r, ∑ i, M i (Fin.castAdd k j) • v i =
      ∑ i, (c * B i j) • v (Fin.castAdd k i))
    (hd : ∀ i j : Fin k, L i (∑ l, M l (Fin.natAdd r j) • v l) =
      if i = j then u i ^ m else 0) :
    M.det = c ^ r * B.det * (∏ i, u i) ^ m := by
  have h (j : Fin r) :
      ∀ i, M i (Fin.castAdd k j) =
        Fin.addCases (fun l => c * B l j) (fun _ : Fin k => (0 : R)) i := by
    apply Fintype.linearIndependent_iffₛ.mp hv
    rw [hb, Fin.sum_univ_add]
    simp
  let C := M.submatrix (Fin.castAdd k) (Fin.natAdd r)
  let D := Matrix.diagonal (fun i => u i ^ m)
  let e : Fin (r + k) ≃ Fin r ⊕ Fin k := finSumFinEquiv.symm
  have hM : Matrix.reindex e e M = Matrix.fromBlocks (c • B) C 0 D := by
    ext i j
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        change M (Fin.castAdd k i) (Fin.castAdd k j) = c * B i j
        simpa using h j (Fin.castAdd k i)
      | inr j => rfl
    | inr i =>
      cases j with
      | inl j =>
        change M (Fin.natAdd r i) (Fin.castAdd k j) = 0
        simpa using h j (Fin.natAdd r i)
      | inr j =>
        change M (Fin.natAdd r i) (Fin.natAdd r j) = D i j
        rw [← residue_column v L hz hu (fun l => M l (Fin.natAdd r j)) i, hd]
        exact (Matrix.diagonal_apply (fun l => u l ^ m) i j).symm
  rw [← Matrix.det_reindex_self e M, hM, Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_smul, Fintype.card_fin, Matrix.det_diagonal, Finset.prod_pow]

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Symbol
