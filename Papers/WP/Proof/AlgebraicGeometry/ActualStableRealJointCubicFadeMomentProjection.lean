import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicFadeMomentSample
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicFadeMomentBend

/-! Extract the moment, side and volume terms of the tested collision angle. -/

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

variable (H : Height (stable_succ hr)) (R : ℝ) {u : ℝ → ℝ} {c : ℝ}

def heightCapBalance (k : ℕ) (ε : ℝ) (u : ℝ → ℝ) (l : b₀) (y : V) :=
  (W₂) H R (i₀ l) y * K.heightCapFlux k ε u l y + K.heightCapEdge H R k ε u l y -
    (W₂) H R (i₀ l) y * (u (K.moment (i₀ l) y) * K.heightCapCoeff k ε l y)

theorem height_cap_projection {k : ℕ} (hk : k < d₀) (ε : ℝ) (hu : ContDiff ℝ 1 u)
    (hc : ∀ z, a / 4 ≤ z → u z = c) (l : b₀) :
    K.heightCapBalance H R k ε u l =ᵐ[volume] fun y =>
      ∑ j : Fin d₀, probeWeight a k j * K.heightCapSample H R ε u (positiveNode a j) l y := by
  filter_upwards [small_full hr l] with y hy
  by_cases hw : ((V₀).normalized S₀ l).realWeight y = 0
  · simp only [heightCapBalance, heightCapFlux, heightCapEdge, heightCapCoeff, heightCapSample,
      hw, zero_mul, mul_zero, add_zero, sub_zero, Finset.sum_const_zero]
  have hg := K.height_cap_germ H R u (i₀ l) (hy hw)
  obtain ⟨hp,hd⟩ := K.cap_profile hu hc (i₀ l) (hy hw)
  have hh := height_smooth H R (hy hw)
  simp only [heightCapBalance, heightCapFlux, heightCapEdge, heightCapCoeff, heightCapSample,
    Weak.normal, Pi.smul_apply, Pi.neg_apply, hg.fderiv_eq, hg.self_of_nhds,
    fderiv_mul (hh.differentiableAt one_ne_zero) (hp.differentiableAt one_ne_zero),
    Pi.mul_apply, hd, Function.comp_apply]
  exact cap_bend_probe K.positive hk _ _ _ _ _ _ _ _ _

end MeasuredCut
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
