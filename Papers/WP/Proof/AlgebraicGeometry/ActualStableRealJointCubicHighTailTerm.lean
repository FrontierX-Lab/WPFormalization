import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicJointFixedWeightActual

/-! First and second moment orders in the fixed-curvature Stokes sum. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open WP.Geometry.Cohomology Filter MeasureTheory
open scoped _root_.Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale Forget Pieces Forget.Descent WP.External.TopPairing
open Collision (stable_succ)
variable {g n : ℕ} (hr : 2 < 2 * g + n)

namespace Drop

attribute [local instance] finiteType
local notation "S₀" => arrows hr
local notation "Y₀" => realDiagram S₀
local notation "V₀" => cover hr
local notation "d₀" => WP.dimension g (n + 1)
local notation "hr₁" => stable_succ hr
local notation "J₀" => Index (families hr₁)
local notation "W₁" => FiniteCover.tracePartition S₀ V₀
local notation "V" => RealModel d₀
local notation "b₀" => Fin (Exists.choose (finite hr))
local notation "i₀" b:max => Cutoff.target (FiniteCover.piece V₀ b)

open Physical OpenSmoothChartArrows WP.External Weak Physical.Boundary

namespace MeasuredCut

variable {hr} {t : Fin n} {a : ℝ} (K : MeasuredCut hr t a) (E : FixedClosed hr)

local notation "W₂" => heightWeight (hr := hr)

def highFixedTerm (p q : ℕ) (ε r : ℝ) (l : b₀) (y : V) :=
  ∑ j ∈ Finset.range (q + 1), orderWeight j *
    K.fixedPowerTerm E (p + 1) j ε (iteratedDeriv (q - j) (rise r)) l y

def highFixedBend (W : CrossWeight hr) (p q : ℕ) (ε r : ℝ) (l : b₀) (y : V) :=
  let i := i₀ l
  let w := ((V₀).normalized S₀ l).realWeight y
  let D := fixedBend (K.N.metrics.curvature 0 i y) (E.form i y)
    (-(localized hr t ε).curvature.val i y)
    (collisionAngular hr t ε i y) (fderiv ℝ (W.value i) y) (p + 1)
  ∑ j ∈ Finset.range (q + 1), orderWeight j *
    (iteratedDeriv (q - j) (rise r) (K.moment i y) * (w * D j))

theorem high_fixed_split (W : CrossWeight hr) (p q : ℕ) (ε r : ℝ) (l : b₀) (y : V) :
    W.value (i₀ l) y * K.highFixedTerm E p q ε r l y + K.highFixedBend E W p q ε r l y =
      ∑ j ∈ Finset.range (q + 1), orderWeight j *
        K.fixedWeightPowerTerm E W (p + 1) j ε (iteratedDeriv (q - j) (rise r)) l y := by
  dsimp only [highFixedTerm, highFixedBend, fixedWeightPowerTerm]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

end MeasuredCut
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
