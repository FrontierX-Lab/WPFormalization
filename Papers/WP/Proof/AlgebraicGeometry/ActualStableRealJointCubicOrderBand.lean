import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicOrderHeight

/-! The higher-order annular defect and its height-truncated integral. -/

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

local notation "W₂" => heightWeight (hr := hr)

def orderBandDefect (ε : ℝ) (N : ℕ) (s : ℝ) (l : b₀) (y : V) :=
  let m := K.moment (i₀ l) y
  (∑ j ∈ Finset.range (N + 1), orderWeight j *
    (K.heightCapFlux j ε (iteratedDeriv (N - j) (rise s)) l y -
      iteratedDeriv (N - j) (rise s) m * K.heightCapCoeff j ε l y)) -
    K.baseDensity (iteratedDeriv (N + 1) (rise s)) l y +
    orderWeight N * rise s m * K.heightCapCoeff N ε l y

def orderBandIntegral (H : Height (stable_succ hr)) (ε : ℝ) (N : ℕ) (s R : ℝ) :=
  ∑ l, ∫ y, (W₂) H R (i₀ l) y * K.orderBandDefect ε N s l y

end MeasuredCut
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
