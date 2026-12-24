import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextKdVSecond
import Papers.WP.Proof.Intersection.KdV.GenusKdV.NumericalTheory
import Papers.WP.Proof.Intersection.KdV.CoefficientKdV.FirstKdVCoefficients
import Papers.WP.Proof.HigherOrder.ClosedBackground

/-! Extract weighted descendant tails from the actual Hessian. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open WP.Analysis.DifferentialPolynomials MvPolynomial

def TimeDesc (f : TimeSeries) (d : List ℤ) : Prop :=
  ∀ L : List ℤ, labelledCoefficient L f = doubleWeight d * tauCorrelator (d ++ L)

theorem desc_hessian (i j : ℕ) : TimeDesc (weightedTauHessian i j) [i,j] := by
  intro L
  simp only [weightedTauHessian, weightedTauGradient, weightedTimeDerivative,
    Derivation.smul_apply, Derivation.map_smul, ← pderiv_topologicalTauPotential,
    labelledCoefficient_smul, labelledCoefficient_twoPartials]
  simp only [doubleWeight, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    Int.toNat_natCast, lenardScale_eq_oddFactorial, List.cons_append, List.nil_append,
    Rat.cast_natCast]
  ring

theorem desc_space {f : TimeSeries} {d : List ℤ} (h : TimeDesc f d) :
    TimeDesc (spatialDerivative f) (d ++ [0]) := by
  intro L
  rw [labelledCoefficient_pderiv, h]
  simp [doubleWeight, show oddFactorial 0 = 1 by decide]

theorem desc_timeB (i : ℕ) : TimeDesc (timeB i) [i,0] := desc_hessian i 0

theorem desc_timeC (i : ℕ) : TimeDesc (timeC i) [i,0,0] :=
  desc_space (desc_timeB i)

theorem desc_timeC_space (i : ℕ) : TimeDesc (spatialDerivative (timeC i)) [i,0,0,0] :=
  desc_space (desc_timeC i)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
