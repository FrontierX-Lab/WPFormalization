import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreCompletion

/-! Positive linear coordinates for a submersion of real relative dimension two. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MeasureTheory Filter WP.Geometry.Cohomology
open scoped ENNReal NNReal Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Collision
open WP.External.TopPairing Pieces

namespace FibrePatch



variable {d e : ℕ} (h : e = d + 1)

theorem reflect_base :
    ∃ A : RealModel e →L[ℝ] RealModel e, A.det = -1 ∧
      ∀ x, projection h (A x) = projection h x := by
  let a : Fin (2 * d) ⊕ Fin (2 * 1) ≃ Fin (2 * e) :=
    finSumFinEquiv.trans (finCongr (by omega))
  let k := a (Sum.inr 0)
  let f (i : Fin (2*e)) : ℝ := if i = k then -1 else 1
  let A := Matrix.toLin' (Matrix.diagonal f)
  refine ⟨A.toContinuousLinearMap,?_,?_⟩
  · change LinearMap.det (Matrix.toLin' (Matrix.diagonal f)) = _
    rw [LinearMap.det_toLin', Matrix.det_diagonal]
    simp [f]
  intro x
  funext i
  change Matrix.toLin' (Matrix.diagonal f) x (a (Sum.inl i)) = x (a (Sum.inl i))
  rw [Matrix.toLin'_apply, Matrix.mulVec_diagonal]
  simp [f,k]

theorem positive_linear (L : RealModel e →L[ℝ] RealModel d) (hs : Function.Surjective L) :
    ∃ A : RealModel e →L[ℝ] RealModel e, 0 < A.det ∧ ∀ y, projection h (A y) = L y := by
  obtain ⟨A,hA,ha⟩ := complete_linear h L hs
  rcases lt_or_gt_of_ne hA with hh|hh
  · obtain ⟨B,hB,hb⟩ := reflect_base h
    refine ⟨B.comp A,?_,fun y => (hb _).trans (ha y)⟩
    change 0 < LinearMap.det (B.toLinearMap.comp A.toLinearMap)
    rw [LinearMap.det_comp]
    change 0 < B.det * A.det
    rw [hB,neg_one_mul]
    exact neg_pos.mpr hh
  exact ⟨A,hh,ha⟩
end FibrePatch

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Collision
