import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicFirstReading
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicOrderDomination
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicCrossFluxSum

/-! Split the physical two-pair flux into the weighted band remainder and the cross term. -/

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

variable {hr} {t : Fin n} {a : ℝ} (K : MeasuredCut hr t a) (G : CrossWeight hr)

local notation "W₂" => heightWeight (hr := hr)

def jointBend (ε s : ℝ) (l : b₀) (y : V) :=
  let i := i₀ l
  ∑ j ∈ Finset.range (1 + 1), orderWeight j *
    (iteratedDeriv (1 - j) (rise s) (K.moment i y) *
      (((V₀).normalized S₀ l).realWeight y *
        bendCoeff (K.N.metrics.curvature 0 i y) (-(localized hr t ε).curvature.val i y)
          (collisionAngular hr t ε i y) (fderiv ℝ (G.value i) y) j))

def weightedBandIntegral (H : Height hr₁) (ε s R : ℝ) :=
  ∑ l, ∫ y, (W₂) H R (i₀ l) y * (G.value (i₀ l) y * K.orderBandDefect ε 1 s l y)

def jointBendIntegral (H : Height hr₁) (ε s R : ℝ) :=
  ∑ l, ∫ y, (W₂) H R (i₀ l) y * K.jointBend G ε s l y

def jointSquareMass (ε s : ℝ) :=
  ∑ l, ∫ y, G.value (i₀ l) y * (rise s (K.moment (i₀ l) y) * K.capSquareDensity ε l y)

def jointBaseMass (s : ℝ) :=
  ∑ l, ∫ y, G.value (i₀ l) y * K.baseDensity (iteratedDeriv 2 (rise s)) l y

theorem joint_flux_balance (ε s : ℝ) (l : b₀) (y : V) :
    let i := i₀ l
    G.value i y * K.orderBandDefect ε 1 s l y + K.jointBend G ε s l y =
      (∑ j ∈ Finset.range (1 + 1), orderWeight j *
        K.crossFluxTerm G j ε (iteratedDeriv (1 - j) (rise s)) l y) +
      -2 * (G.value i y * (rise s (K.moment i y) * K.capSquareDensity ε l y)) -
      G.value i y * K.baseDensity (iteratedDeriv 2 (rise s)) l y := by
  intro i
  have hw : orderWeight 1 = -2 := by norm_num [orderWeight, Nat.factorial]
  dsimp only [orderBandDefect, jointBend, crossFluxTerm, i]
  rw [mul_add, mul_sub, Finset.mul_sum, hw, ← K.height_cap_coeff_one]
  simp only [mul_add, Finset.sum_add_distrib, mul_left_comm (G.value _ _) (orderWeight _)]
  ring

end MeasuredCut
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
