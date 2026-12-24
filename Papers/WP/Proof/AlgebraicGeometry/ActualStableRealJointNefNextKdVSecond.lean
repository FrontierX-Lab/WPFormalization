import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextKdVTime

/-! The second difference is bilinear after eliminating the cubic potential term. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open WP.Analysis.DifferentialPolynomials MvPolynomial

def timeB (i : ℕ) := weightedTauHessian i 0

def timeC (i : ℕ) := spatialDerivative (timeB i)

def timeD12 (i : ℕ) :=
  12 * timeB (i + 1) - 8 * weightedTauHessian i 1 + 2 * spatialDerivative (timeC i)

theorem time_hessian_second (m n : ℕ) :
    12 * (weightedTauHessian m (n + 2) - 2 * weightedTauHessian (m + 1) (n + 1) +
      weightedTauHessian (m + 2) n) =
      6 * (timeC n * timeC m) - timeD12 n * timeB m - timeB n * timeD12 m := by
  have h := congrArg (formalEvolutionHom topologicalInitialJet) (jet_hessian_second m n)
  unfold lenardConcomitant4 at h
  rw [← resolventCoefficient_one] at h
  simp only [map_add, map_sub, map_mul, map_ofNat, jet_weighted_hessian,
    ← spatialDerivative_formalEvolutionHom, jet_weighted_resolvent,
    Function.iterate_succ_apply', Function.iterate_zero_apply] at h
  unfold timeD12 timeC timeB
  linear_combination 3 * h - 2 * weightedTauHessian m 0 * jet_weighted_initial n -
    2 * weightedTauHessian n 0 * jet_weighted_initial m

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
