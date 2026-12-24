import Papers.WP.Proof.RandomGeometry.PrimitiveSeparatingVolumeSum
import Papers.WP.Proof.RandomGeometry.GeneralPlanarRemainderFiberSums
import Papers.WP.Proof.RandomGeometry.GeneralPlanarStarIntegralAsymptotics
import Papers.WP.Proof.RandomGeometry.BoltzmannWpMixtureDefinitions
import Papers.WP.Proof.RandomGeometry.BoltzmannWpMixtureWeights
import Papers.WP.Proof.Tight.ConnectedOriginal
import Papers.WP.Proof.Tight.SeparatingActualExpectation
import Papers.WP.Proof.Tight.SeparatingPrefactor

/-! Exact scalar and geometric statement components missing from the public
proper specializations. These are temporary theorem initializations only. -/
noncomputable section
universe u v w z
namespace WP.V5.Task2.ShortCurves
open WP.External MeasureTheory Filter Set
open scoped _root_.Topology BigOperators Classical ENNReal

/-- The explicit coefficient tilt of a specified analytic generating function.
This definition introduces neither a freely chosen probability law nor a field
asserting any limit theorem. -/
def tiltedCoefficientMass (f : ℂ → ℂ) (n : ℕ) (x : ℝ) : ℝ :=
  WP.realCoeff f n * x ^ n / (f (x : ℂ)).re

/-- The exact Gamma profile in Equation H.7; stable genus-zero types use the
positive natural complexity, without truncating a negative 2g-2 first. -/
def markedGammaScale (g p : ℕ) (Y : ℝ) : ℝ :=
  (4 : ℝ) ^ (-(g : ℤ)) * WP.Z Y ^ (-((WP.complexity g p : ℕ) : ℤ)) *
    WP.r Y ^ ((p : ℝ) / 2) * WP.TightSeparating.gammaWeight (WP.complexity g p)


end WP.V5.Task2.ShortCurves
