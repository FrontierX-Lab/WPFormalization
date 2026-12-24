import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicFadeBandSum

/-! Evaluate both iterated limits on the actual collar without any pointwise twist estimates. -/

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

variable (H : Height (stable_succ hr))

set_option maxHeartbeats 2000000 in
-- The degree-zero flux limit and the linear volume variation cancel with opposite signs.
theorem band_height_limit (hN : GoodPotential hr₁ K.N) (hb : K.HeightBound H)
    (ε : ℝ) {s : ℝ} (hs : 0 < s) (hu : 2 * s ≤ a / 4) :
    (∀ᶠ R in atTop, ∀ l, Integrable fun y => (W₂) H R (i₀ l) y * K.bandDefect ε s l y) ∧
    Tendsto (K.bandIntegral H ε s) atTop
      (𝓝 (-(∑ l, ∫ y, K.baseDensity (deriv (deriv (rise s))) l y) -
        2 * ∑ l, ∫ y, rise s (K.moment (i₀ l) y) * K.heightCapCoeff 1 ε l y)) := by
  have hd : 1 < d₀ := by
    have h := K.stable
    unfold WP.dimension
    omega
  have h₀ := K.height_cap_deriv H hN hb (lt_trans Nat.zero_lt_one hd) ε hs hu
  have h₁ := K.height_cap_rise H hN hb hd ε hs hu
  have hL := tendsto_finsetSum Finset.univ fun l _ => (K.height_base_limit H s l).2
  have hP := tendsto_finsetSum Finset.univ fun l _ => (K.height_slope_limit H ε hs l).2.2
  have h := ((h₀.2.sub hL).sub hP).sub (h₁.2.const_mul 2)
  have cancel (x y z : ℝ) : x - y - x - z = -y - z := by ring
  rw [cancel] at h
  constructor
  · filter_upwards [h₀.1,h₁.1] with R hR hR' using (K.band_integral H ε s R hs hR hR').1
  refine h.congr' ?_
  filter_upwards [h₀.1,h₁.1] with R hR hR' using (K.band_integral H ε s R hs hR hR').2.symm

theorem band_reading (hN : GoodPotential hr₁ K.N) (hb : K.HeightBound H)
    (hc : K.commonSweeps) (ε : ℝ) :
    Tendsto (K.bandReading H ε) (𝓝[>] 0)
      (𝓝 (2 * (volumeCoeff hr t a 1 - K.capSquareIntegral ε))) := by
  have h := (K.base_slope_limit hc).neg.sub ((K.rise_square_limit ε).const_mul 2)
  rw [neg_mul, neg_neg, ← mul_sub] at h
  have hp : 0 < a / 4 / 2 := by have := K.positive; positivity
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds hp)] with s hs ht
  change s < _ at ht
  exact (K.band_height_limit H hN hb ε hs (by linarith)).2.limUnder_eq.symm

end MeasuredCut

end Drop

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
