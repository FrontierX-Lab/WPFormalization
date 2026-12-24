import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicOrderTelescope
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicFadeBand

/-! The arbitrary-order telescoping identity in the actual moment and height chart. -/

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
local notation "V₀" => cover hr
local notation "d₀" => WP.dimension g (n + 1)
local notation "V" => RealModel d₀
local notation "b₀" => Fin (Exists.choose (finite hr))
local notation "i₀" b:max => Cutoff.target (FiniteCover.piece V₀ b)

open Physical OpenSmoothChartArrows WP.External Weak Physical.Boundary

namespace MeasuredCut

variable {hr} {t : Fin n} {a : ℝ} (K : MeasuredCut hr t a)

theorem height_cap_order {j : ℕ} (hj : j < d₀) (ε : ℝ) (l : b₀) (y : V) :
    K.heightCapCoeff j ε l y = ((V₀).normalized S₀ l).realWeight y *
      -orderVolume (K.N.metrics.curvature 0 (i₀ l) y)
        (-(localized hr t ε).curvature.val (i₀ l) y) (j + 1) := by
  rw [heightCapCoeff,probe_cap_order K.positive hj]

theorem height_order_telescope {N : ℕ} (hN : N < d₀) (ε : ℝ) (u : ℝ → ℝ)
    (l : b₀) (y Y : V) :
    let i := i₀ l
    let m := K.moment i y
    let w := ((V₀).normalized S₀ l).realWeight y
    let Q := K.N.metrics.curvature 0 i y
    let T := -(localized hr t ε).curvature.val i y
    let β := collisionAngular hr t ε i y
    let ξ := fderiv ℝ (K.moment i) y
    (∑ j ∈ Finset.range (N + 1), orderWeight j *
      (K.heightCapFlux j ε (iteratedDeriv (N - j) u) l y -
        iteratedDeriv (N - j) u m * K.heightCapCoeff j ε l y)) -
      K.baseDensity (iteratedDeriv (N + 1) u) l y +
      orderWeight N * u m * K.heightCapCoeff N ε l y =
    ∑ j ∈ Finset.range (N + 1), orderFactor j * iteratedDeriv (N + 1 - j) u m *
      (w * orderRemainder Q T β ξ Y j) := by
  intro i m w Q T β ξ
  let f := fun j : ℕ => iteratedDeriv (N + 1 - j) u m
  have he := order_telescope Q T β ξ Y w f N
  have hl : (∑ j ∈ Finset.range (N + 1), orderWeight j *
      (K.heightCapFlux j ε (iteratedDeriv (N - j) u) l y -
        iteratedDeriv (N - j) u m * K.heightCapCoeff j ε l y)) =
      ∑ j ∈ Finset.range (N + 1), orderWeight j *
        (w * (f j * bendCoeff Q T β ξ j) - f (j + 1) * (w * -orderVolume Q T (j + 1))) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := Finset.mem_range.mp hj
    rw [K.height_cap_order (show j < d₀ by omega)]
    unfold f
    rw [show N + 1 - j = N - j + 1 by omega,iteratedDeriv_succ,Nat.add_sub_add_right]
    rfl
  have hlast : f (N + 1) = u m := by simp [f]
  rw [hl,K.height_cap_order hN]
  rw [hlast] at he
  exact he

end MeasuredCut
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
