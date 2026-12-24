import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefMidRatMass

/-! Evaluation in natural numbers with fixed denominators. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop.Mid

open WP.External WP.Analysis.DifferentialPolynomials

private theorem bcheck : ∀ h : Fin 23, 1 ≤ h.val → good (bx h.val) (3 * h.val - 2) := by
  decide +kernel

theorem good_b (h : ℕ) (hh : 1 ≤ h) (ht : h ≤ 22) : good (bx h) (3 * h - 2) :=
  bcheck ⟨h, by omega⟩ hh

private theorem wcheck : ∀ h : Fin 23, 2 ≤ h.val → good (wx h.val) (3 * h.val - 4) := by
  decide +kernel

theorem good_w (h : ℕ) (hh : 2 ≤ h) (ht : h ≤ 22) : good (wx h) (3 * h - 4) :=
  wcheck ⟨h, by omega⟩ hh

private theorem lcheck : ∀ g : Fin 24, 11 ≤ g.val → good (lx g.val) (3 * g.val - 5) := by
  decide +kernel

theorem good_lo (g : ℕ) (hg : 11 ≤ g) (ht : g < 24) : good (lx g) (3 * g - 5) :=
  lcheck ⟨g, ht⟩ hg

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop.Mid
