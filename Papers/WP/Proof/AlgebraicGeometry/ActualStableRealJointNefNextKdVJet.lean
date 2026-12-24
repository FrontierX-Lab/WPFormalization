import Papers.WP.Proof.Intersection.NormalizedTau

/-! Two-point second differences in the actual Lenard jet algebra. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open WP.Analysis.DifferentialPolynomials MvPolynomial

theorem jet_hessian_step (m n : ℕ) :
    tauOmega4 m (n + 1) - tauOmega4 (m + 1) n =
      2 * primitiveProduct4 (m + n + 2) (n + 1) -
        4 * resolventCoefficient (n + 1) * resolventCoefficient (m + 1) := by
  unfold tauOmega4
  rw [show m + (n + 1) + 1 = m + n + 2 by omega,
    show m + 1 + n + 1 = m + n + 2 by omega, Finset.sum_range_succ,
    show m + n + 2 - (n + 1) = m + 1 by omega]
  abel

theorem jet_hessian_second (m n : ℕ) :
    tauOmega4 m (n + 2) - 2 * tauOmega4 (m + 1) (n + 1) + tauOmega4 (m + 2) n =
      4 * resolventCoefficient (n + 2) * resolventCoefficient (m + 1) +
      4 * resolventCoefficient (n + 1) * resolventCoefficient (m + 2) -
      2 * lenardConcomitant4 (resolventCoefficient (n + 1)) (resolventCoefficient (m + 1)) := by
  have h := jet_hessian_step m (n + 1)
  rw [show m + (n + 1) + 2 = m + 1 + n + 2 by omega, primitiveProduct4,
    show m + 1 + n + 2 - (n + 1 + 1) = m + 1 by omega] at h
  linear_combination h - jet_hessian_step (m + 1) n

theorem jet_hessian_initial (m : ℕ) :
    tauOmega4 m 1 =
      12 * resolventCoefficient (m + 2) -
      12 * X 0 * resolventCoefficient (m + 1) -
      2 * ((dx : Jet → Jet)^[2] (resolventCoefficient (m + 1))) := by
  have h := jet_hessian_step m 0
  have h0 : tauOmega4 (m + 1) 0 = 4 * resolventCoefficient (m + 2) := by
    simp [tauOmega4, primitiveProduct4]
    ring
  rw [h0, primitiveProduct4, primitiveProduct4, Nat.add_zero,
    show m + 2 - (0 + 1) = m + 1 by omega] at h
  simp only [resolventCoefficient_zero, resolventCoefficient_one, lenardConcomitant4,
    Function.iterate_succ_apply', Function.iterate_zero_apply,
    Derivation.map_one_eq_zero, map_zero] at h ⊢
  linear_combination h

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
