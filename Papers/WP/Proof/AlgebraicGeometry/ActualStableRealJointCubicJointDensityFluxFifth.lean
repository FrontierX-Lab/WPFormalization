import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicJointDensityFluxLimit
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicJointDensityOther
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicJointWeight

/-! The signed flux difference for the actual two-pair moment in genus five. -/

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

open Sparse.Cubic

def secondRise {u : Fin n} {b : ℝ} (L : MeasuredCut hr u b)
    (hK : ActualReflection hr₁ K.J) (hL : ActualReflection hr₁ L.J)
    (τ : Equiv.Perm (Fin (n + 1))) {r : ℝ} (hs : 0 < r) (hu : 3 * r ≤ b / 4) :
    CrossWeight hr :=
  let h := (cross_rise_profile hs hu 2).choose_spec.choose_spec
  K.jointProfile L hK hL τ (order_rise_smooth r 2) h.2.2 h.2.1

theorem second_rise_deriv {u : Fin n} {b : ℝ} (L : MeasuredCut hr u b)
    (hK : ActualReflection hr₁ K.J) (hL : ActualReflection hr₁ L.J)
    (τ : Equiv.Perm (Fin (n + 1))) {r : ℝ} (hs : 0 < r) (hu : 3 * r ≤ b / 4)
    (i : J₀) {y : V} (hy : y ∈ interior hr i) :
    fderiv ℝ ((K.secondRise L hK hL τ hs hu).value i) y =
      iteratedDeriv 3 (rise r) (K.otherMoment τ u i y) •
        fderiv ℝ (K.otherMoment τ u i) y := by
  let h := (cross_rise_profile hs hu 2).choose_spec.choose_spec
  rw [show 3 = 2 + 1 by rfl, iteratedDeriv_succ]
  exact K.joint_profile_deriv L hK hL τ (order_rise_smooth r 2) h.2.2 h.2.1 i hy

theorem fifth_flux_limit {hr : 2 < 2 * 5 + 3} {b : ℝ} (K : MeasuredCut hr 1 a)
    (L : MeasuredCut hr 2 b) (hK : ActualReflection (stable_succ hr) K.J)
    (hL : ActualReflection (stable_succ hr) L.J) (H : Height (stable_succ hr))
    (hN : GoodPotential (stable_succ hr) K.N) (hb : K.HeightBound H)
    (ε : ℝ) {s : ℝ} (hs : 0 < s) (hu : 3 * s ≤ a / 4) (hv : 3 * s ^ 2 ≤ b / 4) :
    let G := K.secondRise L hK hL (Equiv.swap 0 1) (pow_pos hs 2) hv
    Tendsto (fun R => K.weightedBandIntegral G H ε s R + K.jointBendIntegral G H ε s R)
      atTop (𝓝 (-2 * K.jointSquareMass G ε s -
        jointMoment (g := 5) (n := 2) (by decide) fifthPairs (fun _ => 1) (twoScales s))) := by
  intro G
  rw [(fifth_pair_density K hN s).2]
  exact K.joint_flux_limit G H hN hb (by decide) ε hs hu

end MeasuredCut
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
