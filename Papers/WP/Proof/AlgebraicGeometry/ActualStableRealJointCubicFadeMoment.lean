import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicBendCapRing
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckWaistHeightWeight

/-! Test the collision angle against the moment while cutting off the remaining boundary. -/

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

def heightCapFlux (k : ℕ) (ε : ℝ) (u : ℝ → ℝ) (l : b₀) (y : V) :=
  let i := i₀ l
  ((V₀).normalized S₀ l).realWeight y * (deriv u (K.moment i y) *
    bendCoeff (K.N.metrics.curvature 0 i y) (-(localized hr t ε).curvature.val i y)
      (collisionAngular hr t ε i y) (fderiv ℝ (K.moment i) y) k)

def heightCapEdge (H : Height hr₁) (R : ℝ) (k : ℕ) (ε : ℝ) (u : ℝ → ℝ) (l : b₀) (y : V) :=
  let i := i₀ l
  ((V₀).normalized S₀ l).realWeight y * (u (K.moment i y) *
    bendCoeff (K.N.metrics.curvature 0 i y) (-(localized hr t ε).curvature.val i y)
      (collisionAngular hr t ε i y) (fderiv ℝ ((W₂) H R i) y) k)

def heightCapCoeff (k : ℕ) (ε : ℝ) (l : b₀) (y : V) :=
  let i := i₀ l
  let Q := K.N.metrics.curvature 0 i y
  ((V₀).normalized S₀ l).realWeight y * ∑ j : Fin d₀, probeWeight a k j *
    (liouville Q - liouville (Q - positiveNode a j • (localized hr t ε).curvature.val i y))

theorem height_cap_coeff_one (ε : ℝ) : K.heightCapCoeff 1 ε = K.capSquareDensity ε := by
  funext l y
  rw [heightCapCoeff, probe_cap_square K.positive]
  rfl

def heightCapTest (H : Height hr₁) (R : ℝ) (u : ℝ → ℝ) (i : J₀) : V → ℝ :=
  (interior hr i).indicator (fun y => (W₂) H R i y * u (K.moment i y))

end MeasuredCut
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
