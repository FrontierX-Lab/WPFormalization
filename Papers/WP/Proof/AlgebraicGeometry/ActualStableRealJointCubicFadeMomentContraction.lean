import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicFadeBase
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicFadeMomentError

/-! Express the moment discrepancy using only the angle error and contracted curvature. -/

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

variable {hr} {t : Fin n} {a : ℝ} (K : MeasuredCut hr t a)


local notation "W₂" => heightWeight (hr := hr)

theorem height_cap_coeff_zero (ε : ℝ) (l : b₀) (y : V) :
    K.heightCapCoeff 0 ε l y = ((V₀).normalized S₀ l).realWeight y *
      -deriv (fun z : ℝ => liouville (K.N.metrics.curvature 0 (i₀ l) y +
        z • -(localized hr t ε).curvature.val (i₀ l) y)) 0 := by
  have hd : 0 < d₀ := by
    have hs := K.stable
    unfold WP.dimension
    omega
  rw [heightCapCoeff, probe_cap_first K.positive hd]

theorem height_cap_error (ε : ℝ) (u : ℝ → ℝ) (l : b₀) (y τ : V)
    (hQ : ∀ v, K.N.metrics.curvature 0 (i₀ l) y ![τ, v] =
      -fderiv ℝ (K.moment (i₀ l)) y v) :
    let i := i₀ l
    let Q := K.N.metrics.curvature 0 i y
    let E := -(localized hr t ε).curvature.val i y
    let β := collisionAngular hr t ε i y
    let m := K.moment i y
    (-K.baseDensity (deriv (deriv u)) l y) + K.heightCapFlux 0 ε (deriv u) l y -
      deriv u m * K.heightCapCoeff 0 ε l y - 2 * K.heightCapFlux 1 ε u l y =
    ((V₀).normalized S₀ l).realWeight y * ((β ![τ] - 1) *
      (deriv (deriv u) m * liouville Q -
        deriv u m * deriv (fun z : ℝ => liouville (Q + z • E)) 0) -
      deriv u m * flux Q 0 β (capSlot E τ)) := by
  intro i Q E β m
  rw [K.height_cap_coeff_zero]
  exact cap_weighted_error Q E β _ τ hQ (((V₀).normalized S₀ l).realWeight y)
    (deriv u m) (deriv (deriv u) m)

end MeasuredCut
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
