import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointOnePointInterior
import Papers.WP.Proof.Geometry.NefMixedIntersection
import Papers.WP.Proof.Intersection.KdV.GenusKdV.NumericalTheory

/-! An exact criterion retaining the original geometric realization. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePoint

open WP.External WP.NefFoundations

open WP.Analysis.DifferentialPolynomials

theorem as_mixedJ {P : PsiTheory} (R : IntersectionRealization.{0} P)
    {g k : ℕ} (hg : 1 ≤ g) (hk : k ≤ dimension g 1) :
    degreeAt (R.classes g 1) k = mixedJ P g k := by
  have hd : dimension g 1 = 3*g-2 := by unfold dimension; omega
  rw [WP.Geometry.mixedJ_eq_geometric_integral P R g k hg (by omega), degreeAt, hd]

theorem original_iff :
    (∀ P : PsiTheory, ∀ g : ℕ, 2 ≤ g → Nonempty (OnePointNefRealization.{0} P g)) ↔
      Nonempty (IntersectionRealization.{0} topologicalPsiTheory) ∧
      ∀ g k : ℕ, 3 ≤ g → 1 ≤ k → k + 1 < 3*g-2 →
        mixedJ topologicalPsiTheory g (k-1) * mixedJ topologicalPsiTheory g (k+1) ≤
          mixedJ topologicalPsiTheory g k ^ 2 := by
  have aux : ∀ (R : IntersectionRealization.{0} topologicalPsiTheory)
      (g k : ℕ), 3 ≤ g → 1 ≤ k → k + 1 < 3*g-2 →
      (degreeAt (R.classes g 1) (k-1) * degreeAt (R.classes g 1) (k+1) ≤
        degreeAt (R.classes g 1) k ^ 2 ↔
      mixedJ topologicalPsiTheory g (k-1) * mixedJ topologicalPsiTheory g (k+1) ≤
        mixedJ topologicalPsiTheory g k ^ 2) := by
    intro R g k hg hk ht
    have hd : dimension g 1 = 3*g-2 := by unfold dimension; omega
    rw [as_mixedJ R (k := k-1) (by omega) (by omega),
      as_mixedJ R (k := k+1) (by omega) (by omega), as_mixedJ R (k := k) (by omega) (by omega)]
  constructor
  · intro h
    obtain ⟨N⟩ := h topologicalPsiTheory 2 le_rfl
    refine ⟨⟨N.realization⟩, ?_⟩
    intro g k hg hk ht
    apply (aux N.realization g k hg hk ht).mp
    exact (row_iff N.realization (g := g) (by omega)).mp (h _ _ (by omega)) hg k hk
      (by unfold dimension; omega)
  rintro ⟨⟨R⟩, h⟩ P g hg
  rw [PsiTheory.eq_of_unique P topologicalPsiTheory]
  apply (row_iff R hg).mpr
  intro hg' k hk ht
  have hd : k + 1 < 3*g-2 := by unfold dimension at ht; omega
  exact (aux R g k hg' hk hd).mpr (h g k hg' hk hd)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePoint
