import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicFirstMoments
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicFadeRate

/-! The physical moment at every order, before removing the height cutoff. -/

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


theorem order_base_limit (hc : K.commonSweeps) {N : ℕ} (hd : N < d₀) :
    Tendsto (fun s => ∑ l, ∫ y, K.baseDensity (iteratedDeriv (N+1) (rise s)) l y)
      (𝓝[>] 0) (𝓝 (orderWeight N * volumeCoeff hr t a N)) := by
  have h := tendsto_finsetSum (Finset.range d₀)
    (fun j _ => (order_moment_limit N j).mul_const (volumeCoeff hr t a j))
  simp only [ite_mul,zero_mul,Finset.sum_ite_eq',ite_eq_left (Finset.mem_range.mpr hd)] at h
  have hpos : 0 < a / (d₀ : ℝ) / 4 / 3 := by
    have ha := K.positive
    have hn := Nat.zero_lt_of_lt hd
    positivity
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds hpos)] with s hs ht
  change 0 < s at hs
  change s < _ at ht
  have hstrip : OnStrip (a / d₀ / 4) (iteratedDeriv (N+1) (rise s)) :=
    ⟨s / 2, 3 * s, half_pos hs, by linarith, fun _ hx => order_rise_off hs hx N⟩
  exact (K.base_integral hc (order_rise_smooth s _).continuous hstrip).symm

end MeasuredCut
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
