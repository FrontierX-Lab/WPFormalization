import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneFiniteResidueDeterminant

/-! Compare the two orders of taking a determinant of successive restrictions.
Simultaneous reindexing keeps track of the permutation without an arbitrary sign. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.AlgebraicGeometry.MarkedCurves.ArbitraryLogarithmic

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.Symbol

variable {R : Type} [CommRing R] {g n d r s m k l : ℕ}
    {F G H : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n}

def rotate (r k l : ℕ) : Fin (r + k + l) ≃ Fin (r + l + k) :=
  finSumFinEquiv.symm.trans
    ((Equiv.sumCongr finSumFinEquiv.symm (Equiv.refl _)).trans
    ((Equiv.sumAssoc _ _ _).trans
    ((Equiv.sumCongr (Equiv.refl _) (Equiv.sumComm _ _)).trans
    ((Equiv.sumAssoc _ _ _).symm.trans
    ((Equiv.sumCongr finSumFinEquiv (Equiv.refl _)).trans finSumFinEquiv)))))

theorem rotate_columns {A : Type} {v : Fin (r + k + l) → A} {w : Fin (r + l + k) → A}
    (h : ∀ i, v (Fin.castAdd l (Fin.castAdd k i)) = w (Fin.castAdd k (Fin.castAdd l i)))
    (j : ∀ i, v (Fin.castAdd l (Fin.natAdd r i)) = w (Fin.natAdd (r + l) i))
    (t : ∀ i, v (Fin.natAdd (r + k) i) = w (Fin.castAdd k (Fin.natAdd r i))) :
    v = w ∘ rotate r k l := by
  funext i
  refine Fin.addCases (Fin.addCases (fun b => ?_) (fun b => ?_)) (fun b => ?_) i
  · simpa [rotate] using t b
  · simpa [rotate] using h b
  · simpa [rotate] using j b

variable {A : Type} [CommRing A] [Algebra R A]
    {v : Fin r → A} {w : Fin s → A} {x : Fin r → A} {y : Fin s → A}
    {M : Matrix (Fin r) (Fin r) R} {N : Matrix (Fin s) (Fin s) R}
    {Z : Matrix (Fin s) (Fin r) R}

theorem rotate_det (e : Fin r ≃ Fin s) (hv : v = w ∘ e) (hy : LinearIndependent R y)
    (hM : Records v x (RingHom.id A) M) (hN : Records w y (RingHom.id A) N)
    (hZ : Records x y (RingHom.id A) Z) :
    N.det = (Z.submatrix e id).det * M.det := by
  have ht : Records v y (RingHom.id A) (N.submatrix id e) := by
    rw [hv]
    exact fun i => hN (e i)
  have h : Z * M = N.submatrix id e :=
    (show Records v y (RingHom.id A) (Z * M) from hM.comp hZ (fun _ => rfl)).unique ht hy
  have hm : N.submatrix e e = Z.submatrix e id * M := by
    rw [← Matrix.submatrix_id_id M,
      ← Matrix.submatrix_mul Z _ e id id Function.bijective_id, h]
    rfl
  rw [← Matrix.det_mul, ← hm, Matrix.det_submatrix_equiv_self]

def joint (e : Fin r ≃ Fin s) (p : SectionBasis F d r) (q : SectionBasis F d s) : R :=
  ((p.matrix q (Iso.refl F)).submatrix e id).det

theorem joint_comp (e : Fin r ≃ Fin s) (p : SectionBasis F d r) (q q' : SectionBasis F d s) :
    joint e p q' = q.factor q' (Iso.refl F) * joint e p q := by
  rw [joint, joint, ← Iso.refl_trans (Iso.refl F), SectionBasis.matrix_comp p q,
    Iso.refl_trans, SectionBasis.factor_same, Matrix.submatrix_mul _ _ e e id e.bijective,
    Matrix.det_mul, Matrix.det_submatrix_equiv_self]

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Symbol
