import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneSplitVolume

/-! Compute the determinant of multiplication on the quotient by a moving
equation via two minors. Neither minor uses labelled point evaluations. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.AlgebraicGeometry.MarkedCurves.ArbitraryLogarithmic

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.Symbol

variable {R : Type} [CommRing R] {a b d g k m n r s t l : ℕ}
    {F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n}

variable {C : Cut F a k} {x : SectionBasis F d r} {D : Cut F b l}

theorem values_mul (D : Cut F b l) (v : Fin k → ringOf F) :
    (values C (fun i => D.eqn * v i)).det = along D C * (values C v).det := by
  have he : values C (fun i => D.eqn * v i) =
      Matrix.diagonal (fun i => C.eval i D.eqn) * values C v := by
    ext i j
    simp [Matrix.diagonal_mul, values]
  rw [he, Matrix.det_mul, Matrix.det_diagonal, along]

theorem values_last (p : Columns C x m) :
    (values C (fun i => p.frame.val (Fin.natAdd r i))).det = 1 := by
  have he : values C (fun i => p.frame.val (Fin.natAdd r i)) = 1 := by
    ext i j
    exact (p.last i j).trans Matrix.one_apply.symm
  rw [he, Matrix.det_one]

theorem minor [Nontrivial R] (p : Columns C x m) (B : SectionBasis F m s)
    (v : Fin k → ringOf F) (hv : ∀ i, v i ∈ actualStablePowerPiece F m) :
    volume B (augmented C.eqn x v) =
      (p.frame.unit B (Iso.refl F) : R) * (values C v).det := by
  have hm : ∀ i, augmented C.eqn x v i ∈ actualStablePowerPiece F m := by
    refine Fin.addCases (fun j => ?_) (fun j => ?_)
    · rw [augmented, Fin.addCases_left, ← p.first]
      exact p.frame.mem _
    · rw [augmented, Fin.addCases_right]
      exact hv j
  rw [volume_change B p.frame hm, volume_first p v hv]
  rfl

variable {w u e : ℕ} {z : SectionBasis F e w}

theorem minor_up [Nontrivial R] (p : Columns C z t) (B : SectionBasis F t u)
    (v : Fin k → ringOf F) (hv : ∀ i, v i ∈ actualStablePowerPiece F m)
    (ht : b + m = t) :
    volume B (augmented C.eqn z (fun i => D.eqn * v i)) =
      (p.frame.unit B (Iso.refl F) : R) * (along D C * (values C v).det) := by
  have hm (i) : D.eqn * v i ∈ actualStablePowerPiece F t := by
    rw [← ht]
    exact SetLike.mul_mem_graded (A := actualStablePowerPiece F) D.grade (hv i)
  rw [minor p B _ hm, values_mul]

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Symbol
