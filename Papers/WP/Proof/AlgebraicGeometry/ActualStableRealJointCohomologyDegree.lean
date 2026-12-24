import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCohomologyPairing

/-! Top degree on the same cohomology and the signed convention on all lists. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.External
variable {g n : ℕ}


theorem cohomologyData_vanish (g n : ℕ) (m : ℕ) (d : Fin n → ℕ)
    (hd : m + ∑ i, d i ≠ WP.dimension g n) :
    mixedIntegral (cohomologyData g n) m d = 0 := by
  by_cases h : WP.Stable g n
  · rw [cohomologyData_mixed h, ← actual_mixed_eq h]
    exact actual_mixed_support h m d hd
  exact (cohomologyData g n).dimension_vanish m d hd

theorem cohomologyData_signed :
    TopPairing.geometricPsi cohomologyData = geometricPsi :=
  signed_identity cohomologyData cohomologyData_atlas

theorem cohomologyData_signed_zero (g : ℕ) (e : List ℤ)
    (he : ¬ WP.Stable g e.length ∨ (∃ k ∈ e, k < 0) ∨
      e.sum ≠ 3 * (g : ℤ) - 3 + e.length) :
    TopPairing.geometricPsi cohomologyData g e = 0 := by
  rw [cohomologyData_signed]
  exact geometricPsi_vanish g e he

theorem cohomologyData_degree_test (g n : ℕ) (m : ℕ) (d : Fin n → ℕ)
    (he : mixedIntegral (cohomologyData g n) m d ≠ 0) :
    m + ∑ i, d i = WP.dimension g n :=
  Classical.byContradiction fun hd => he (cohomologyData_vanish g n m d hd)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
