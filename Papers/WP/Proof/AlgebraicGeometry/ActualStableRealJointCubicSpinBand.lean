import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicSpinCompare
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicSpinSize
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicFadeBand
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicFadeMomentContraction

/-! Evaluate the physical band against a local vertical rotation without inverting WP. -/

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

def spinGap (i : J₀) (y v : V) :=
  fderiv ℝ (K.moment i) y + capSlot (K.N.metrics.curvature 0 i y) v

theorem spin_decomposition (ε s : ℝ) (l : b₀) (y v : V) :
    let i := i₀ l
    let Q := K.N.metrics.curvature 0 i y
    let T := -(localized hr t ε).curvature.val i y
    let β := collisionAngular hr t ε i y
    let ζ := K.spinGap i y v
    let m := K.moment i y
    let f := deriv (rise s)
    K.bandDefect ε s l y = (W₁).weight l y *
      ((β ![v] - 1) * (deriv f m * liouville Q -
        f m * deriv (fun z : ℝ => liouville (Q + z • T)) 0) -
        f m * flux Q 0 β (capSlot T v) +
        (deriv f m * bendCoeff Q T β ζ 0 - 2 * f m * bendCoeff Q T β ζ 1)) := by
  have hd : 1 < d₀ := by
    have hs := K.stable
    unfold WP.dimension
    omega
  intro i Q T β ζ m f
  rw [bandDefect,K.height_cap_coeff_zero]
  exact cap_comparison hd Q T β (fderiv ℝ (K.moment i) y) v ((W₁).weight l y)
    (f m) (deriv f m)

local notation "c₀" => complexify d₀
local notation "j₀" b:max => Projection.onIndex (forget hr) (i₀ b)

set_option maxHeartbeats 1500000 in
-- Use the actual vertical rotation on a full neighborhood, including rank-deficient points.
theorem spin_local (ε : ℝ) (l : b₀) {b : V} (hb : b ∈ (Y₀).chart (i₀ l))
    (hz : (sectionAt hr t).coord (i₀ l) b = 0)
    (hs : _root_.AlgebraicGeometry.Smooth
      (Pieces.curve (domains hr) (j₀ l)
        ((forget hr).onChart (i₀ l) ((c₀) b))).prestable.projection) :
    ∃ (Y : V → V) (C : ℝ), 0 ≤ C ∧ ∀ᶠ y in 𝓝 b,
      let i := i₀ l
      let z := (sectionAt hr t).coord i y
      let β := collisionAngular hr t ε i y
      y ∈ interior hr i →
        fderiv ℝ ((forget hr).chartMap i) y (Y y) = 0 ∧
        ‖Y y‖ ≤ C * ‖z‖ ∧ ‖β ![Y y] - 1‖ ≤ C * ‖z‖ ∧
        β ![Y y] - 1 = -K.orbitConnection ε i y (Y y) := by
  obtain ⟨A,C,_,hC,h⟩ := rotation_uniform (i₀ l) K hb hz ε hs
  refine ⟨realRotation hr (i₀ l) t A,C,hC,?_⟩
  filter_upwards [h] with y hy
  intro i z β hi
  have hn := section_nonzero hr t i hi.1 hi.2.2
  refine ⟨hy.1,hy.2.2.1,hy.2.2.2 hn,?_⟩
  rw [K.orbitConnection_apply]
  exact rotation_angle hr i t hi.1 hn _ hy.2.1 ε

end MeasuredCut

end Drop

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
