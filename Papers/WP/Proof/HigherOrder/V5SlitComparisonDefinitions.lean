import Mathlib
import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic

noncomputable section
open Set Filter InnerProductSpace
open scoped Topology
namespace WP.V5.Task2.HigherOrder.Repr2

/-- The actual compact real slit [-T,T] inside the complex plane. -/
def realSlit (T : ℝ) : Set ℂ := {z | z.im = 0 ∧ |z.re| ≤ T}

def slitDisk (R T : ℝ) : Set ℂ := Metric.ball 0 R \ realSlit T

/-- Harmonic measure of the slit is the continuous Dirichlet solution with value
one on the slit and zero on the outer circle. Values outside the closed disk
are irrelevant. This is a specification, not an inhabitant or existence assertion. -/
def SlitDirichletWeight (R T : ℝ) (ω : ℂ → ℝ) : Prop :=
  ContinuousOn ω (Metric.closedBall 0 R) ∧
  HarmonicOnNhd ω (slitDisk R T) ∧
  (∀ z ∈ realSlit T, ω z = 1) ∧
  (∀ z : ℂ, ‖z‖ = R → ω z = 0)

/-- The maximum of the two reciprocal branch norms implements the branch at
infinity in log|w+sqrt(w^2-1)| without relying on the principal square root
having the appropriate sign on the negative real half-plane. -/
def slitGreen (w : ℂ) : ℝ :=
  Real.log (max ‖w+Complex.sqrt (w^2-1)‖ ‖w-Complex.sqrt (w^2-1)‖)

end WP.V5.Task2.HigherOrder.Repr2
