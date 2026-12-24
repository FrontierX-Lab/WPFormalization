import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicOrderBand
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicSingleFluxSum
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicFirstDensity
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicFirstRate
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicSingleCap

/-! First remove the height cutoff at a fixed positive moment scale. -/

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


def orderDifference (ε : ℝ) (N : ℕ) (s : ℝ) :=
  (0 - ∑ l, ∫ y, K.baseDensity (iteratedDeriv (N+1) (rise s)) l y) +
    orderWeight N * ∑ l, ∫ y, rise s (K.moment (i₀ l) y) * K.heightCapCoeff N ε l y

set_option maxHeartbeats 2600000 in
-- Normalize the three integrable summands over the same finite physical atlas.
theorem order_difference_limit (H : Height hr₁) (hN : GoodPotential hr₁ K.N)
    (hb : K.HeightBound H) {N : ℕ} (hD : N < d₀) (ε : ℝ) {s : ℝ}
    (hs : 0 < s) (hu : 3 * s ≤ a / 4) :
    Tendsto (K.orderBandIntegral H ε N s) atTop (𝓝 (K.orderDifference ε N s)) := by
  have hf := K.sum_single_flux_limit H hN hb hD ε hs hu
  have hg := K.order_density_limit H s (N+1)
  have hc (z : ℝ) : ‖rise s z‖ ≤ 1 := by
    rw [rise, Real.norm_eq_abs, abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  have hk := K.height_cap_volume_limit H N ε (rise_smooth s).continuous hc
  have ht := (hf.2.sub (tendsto_finsetSum Finset.univ (fun l _ => (hg l).2))).add
    ((tendsto_finsetSum Finset.univ (fun l _ => (hk l).2.2)).const_mul (orderWeight N))
  refine ht.congr' ?_
  filter_upwards [hf.1] with R hR
  dsimp only [Pi.add_apply,Pi.sub_apply,orderBandIntegral]
  rw [← Finset.sum_sub_distrib,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← integral_sub (hR l) ((hg l).1 R),← integral_const_mul]
  rw [← integral_add]
  case hf => exact (hR l).sub ((hg l).1 R)
  case hg => exact ((hk l).2.1 R).const_mul _
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only [orderBandDefect,Pi.add_apply,Pi.sub_apply]
  ring

theorem order_difference_value (hc : K.commonSweeps) {N : ℕ} (hD : N < d₀) (ε : ℝ) :
    Tendsto (K.orderDifference ε N) (𝓝[>] 0)
      (𝓝 (orderWeight N * (K.capOrderIntegral ε N - volumeCoeff hr t a N))) := by
  have ht := (tendsto_const_nhds (x := (0 : ℝ)) |>.sub (K.order_base_limit hc hD)).add
    ((K.rise_order_limit ε N).const_mul (orderWeight N))
  rw [show orderWeight N * (K.capOrderIntegral ε N - volumeCoeff hr t a N) =
    0 - orderWeight N * volumeCoeff hr t a N + orderWeight N * K.capOrderIntegral ε N by ring]
  exact ht

end MeasuredCut
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
