import Papers.WP.Proof.AlgebraicGeometry.ActualGrassmannianPivotTransitions

/-! Explicit inverse maps between the two coordinate systems on a Grassmannian overlap. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry

variable {R S ι : Type} [CommRing R] [CommRing S] {r s : ℕ}

private abbrev p (e : (Fin r ⊕ Fin s) ≃ ι) (j : Fin r) := e (.inl j)

/-- The actual quotient matrix in the original ambient coordinates. -/
def actualPivotChartMatrix (e : (Fin r ⊕ Fin s) ≃ ι) (X : Matrix (Fin r) (Fin s) R) :
    Matrix (Fin r) ι R :=
  fun i k => Sum.elim (fun j => if i = j then 1 else 0) (X i) (e.symm k)

private def readChart (e : (Fin r ⊕ Fin s) ≃ ι) (T : Matrix (Fin r) ι R) :
    Matrix (Fin r) (Fin s) R := fun i j => T i (e (.inr j))

private theorem chart_pivot (e : (Fin r ⊕ Fin s) ≃ ι) (X : Matrix (Fin r) (Fin s) R) :
    actualPivotColumns (actualPivotChartMatrix e X) (p e) = 1 := by
  ext i j
  simp only [actualPivotColumns, actualPivotChartMatrix, p, Equiv.symm_apply_apply,
    Sum.elim_inl, Matrix.one_apply]

private theorem read_chart (e : (Fin r ⊕ Fin s) ≃ ι) (X : Matrix (Fin r) (Fin s) R) :
    readChart e (actualPivotChartMatrix e X) = X := by
  ext i j
  simp only [readChart, actualPivotChartMatrix, Equiv.symm_apply_apply, Sum.elim_inr]

private theorem chart_read (e : (Fin r ⊕ Fin s) ≃ ι) (T : Matrix (Fin r) ι R)
    (h : actualPivotColumns T (p e) = 1) : actualPivotChartMatrix e (readChart e T) = T := by
  ext i k
  obtain ⟨j, rfl⟩ := e.surjective k
  cases j with
  | inl j =>
    simp only [actualPivotChartMatrix, Equiv.symm_apply_apply, Sum.elim_inl]
    have hj := congrArg (fun A : Matrix (Fin r) (Fin r) R => A i j) h
    simpa only [actualPivotColumns, p, Matrix.one_apply] using hj.symm
  | inr j => simp only [actualPivotChartMatrix, Equiv.symm_apply_apply, Sum.elim_inr, readChart]

/-- The second coordinate minor is invertible on the original overlap. -/
abbrev actualPivotChartIntersection (R : Type) [CommRing R] (e f : (Fin r ⊕ Fin s) ≃ ι) :=
  {X : Matrix (Fin r) (Fin s) R //
    IsUnit (actualPivotColumns (actualPivotChartMatrix e X) (p f)).det}

private def crossChart (e f : (Fin r ⊕ Fin s) ≃ ι) (X : actualPivotChartIntersection R e f) :
    actualPivotChartIntersection R f e := by
  let M := actualPivotChartMatrix e X.val
  have he : IsUnit (actualPivotColumns M (p e)).det := by
    rw [show actualPivotColumns M (p e) = 1 from chart_pivot e X.val, Matrix.det_one]
    exact isUnit_one
  refine ⟨readChart f (actualPivotTransition M (p f)), ?_⟩
  rw [chart_read f _ (actualPivotTransition_columns M (p f) X.property)]
  exact (actualPivotTransition_cocycle M (p f) (p e) X.property he).1

private theorem crossChart_inv (e f : (Fin r ⊕ Fin s) ≃ ι)
    (X : actualPivotChartIntersection R e f) :
    crossChart f e (crossChart e f X) = X := by
  let M := actualPivotChartMatrix e X.val
  have h : actualPivotColumns M (p e) = 1 := chart_pivot e X.val
  have he : IsUnit (actualPivotColumns M (p e)).det := by
    rw [h, Matrix.det_one]
    exact isUnit_one
  apply Subtype.ext
  change readChart e (actualPivotTransition
    (actualPivotChartMatrix f (readChart f (actualPivotTransition M (p f)))) (p e)) = X.val
  rw [chart_read f _ (actualPivotTransition_columns M (p f) X.property),
    (actualPivotTransition_cocycle M (p f) (p e) X.property he).2,
    actualPivotTransition, h, inv_one, Matrix.one_mul]
  exact read_chart e X.val

/-- In either chart the overlap represents exactly the same quotients over any test ring. -/
def actualPivotChartOverlapEquiv (R : Type) [CommRing R] (e f : (Fin r ⊕ Fin s) ≃ ι) :
    actualPivotChartIntersection R e f ≃ actualPivotChartIntersection R f e where
  toFun := crossChart e f
  invFun := crossChart f e
  left_inv := crossChart_inv e f
  right_inv := crossChart_inv f e

theorem actualPivotChartOverlapEquiv_baseChange (φ : R →+* S) (e f : (Fin r ⊕ Fin s) ≃ ι)
    (X : actualPivotChartIntersection R e f) (Y : actualPivotChartIntersection S e f)
    (h : X.val.map φ = Y.val) :
    (actualPivotChartOverlapEquiv R e f X).val.map φ =
      (actualPivotChartOverlapEquiv S e f Y).val := by
  have hM : (actualPivotChartMatrix e X.val).map φ = actualPivotChartMatrix e Y.val := by
    rw [← h]
    ext i j
    cases hj : e.symm j with
    | inl k =>
      by_cases h : i = k <;> simp [actualPivotChartMatrix, hj, h]
    | inr k => simp only [Matrix.map_apply, actualPivotChartMatrix, hj, Sum.elim_inr]
  have he := actualPivotTransition_map φ (actualPivotChartMatrix e X.val) (p f) X.property
  rw [hM] at he
  exact congrArg (readChart f) he

end WP.AlgebraicGeometry
