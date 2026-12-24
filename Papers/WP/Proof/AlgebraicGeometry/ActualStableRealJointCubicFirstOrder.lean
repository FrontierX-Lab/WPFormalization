import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicOrderLimit
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicFirstReading
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicWaistVanish

/-! All actual coefficients are compact cap coefficients. -/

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


theorem waist_cap_order (hK : ActualReflection hr₁ K.J) (hN : GoodPotential hr₁ K.N)
    (hc : K.commonSweeps) (ε : ℝ) {N : ℕ} (hd : N < d₀) :
    volumeCoeff hr t a N = K.capOrderIntegral ε N := by
  obtain ⟨H,hb⟩ := K.height_bound_exists hN
  have h : ∀ᶠ s in 𝓝[>] (0 : ℝ), Tendsto (K.orderBandIntegral H ε N s)
      atTop (𝓝 (K.orderDifference ε N s)) := by
    have ha := K.positive
    filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds (show 0 < a / 4 / 3 by positivity))] with s hs h
    change s < a / 4 / 3 at h
    exact K.order_difference_limit H hN hb hd ε hs (by linarith)
  have he := tendsto_nhds_unique (K.order_difference_value hc hd ε)
    (K.order_band_vanishes hK hN H ε N hd h)
  have hw : orderWeight N ≠ 0 := by
    unfold orderWeight
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (by positivity)
  exact (sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hw)).symm

end MeasuredCut
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
