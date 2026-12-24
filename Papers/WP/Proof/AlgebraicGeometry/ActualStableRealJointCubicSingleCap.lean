import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicOrderHeight

/-! Compact volume differences and exhaustion limits for every single-cut coefficient. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open WP.Geometry.Cohomology Filter MeasureTheory
open scoped _root_.Topology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale Forget Pieces Forget.Descent WP.External.TopPairing
open Collision (stable_succ)
variable {g n : ℕ} (hr : 2 < 2 * g + n)

namespace Drop

attribute [local instance] finiteType
local notation "S₀" => arrows hr
local notation "V₀" => cover hr
local notation "d₀" => WP.dimension g (n + 1)
local notation "b₀" => Fin (Exists.choose (finite hr))
local notation "i₀" b:max => Cutoff.target (FiniteCover.piece V₀ b)

open Physical OpenSmoothChartArrows WP.External Weak Physical.Boundary

namespace MeasuredCut

variable {hr} {t : Fin n} {a : ℝ} (K : MeasuredCut hr t a)

local notation "W₂" => heightWeight (hr := hr)

def capOrderIntegral (ε : ℝ) (j : ℕ) : ℝ := ∑ l, ∫ y, K.heightCapCoeff j ε l y

theorem cap_order_sum (ε : ℝ) (j : ℕ) :
    K.capOrderIntegral ε j =
      ∑ i : Fin d₀, probeWeight a j i *
        (capVolume hr t 0 0 - capVolume hr t 0 (positiveNode a i)) := by
  have he (l : b₀) : K.heightCapCoeff j ε l = fun y =>
      ∑ i : Fin d₀, -probeWeight a j i * K.levelCapFactor (positiveNode a i) ε ε l y := by
    funext y
    rw [heightCapCoeff, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [levelCapFactor, radial_endpoint, capCurv, smul_neg, smul_smul,
      div_mul_cancel₀ _ K.positive.ne', sub_eq_add_neg (K.N.metrics.curvature 0 _ _),
      mul_left_comm, neg_mul, ← mul_neg, ← mul_neg, neg_sub]
  have h := (finite_average (fun i : Fin d₀ => -probeWeight a j i)
    (fun i => K.levelCapFactor (positiveNode a i) ε ε)
    (fun i => (K.level_cap_factors (positiveNode a i) ε ε).1)).2
  unfold capOrderIntegral
  simp_rw [he]
  rw [h]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [K.level_cap_mass, neg_mul, ← mul_neg, neg_sub]

theorem height_order_limit (H : Height (stable_succ hr)) (ε : ℝ) (j : ℕ) :
    Tendsto (fun R => ∑ l, ∫ y, (W₂) H R (i₀ l) y * K.heightCapCoeff j ε l y)
      atTop (𝓝 (K.capOrderIntegral ε j)) := by
  refine tendsto_finsetSum Finset.univ fun l _ => ?_
  simpa only [one_mul] using (K.height_cap_volume_limit H j ε
    (continuous_const (y := (1 : ℝ))) (C := 1) (fun _ => le_of_eq (norm_one)) l).2.2

theorem rise_order_limit (ε : ℝ) (j : ℕ) :
    Tendsto (fun s => ∑ l, ∫ y, rise s (K.moment (i₀ l) y) * K.heightCapCoeff j ε l y)
      (𝓝[>] 0) (𝓝 (K.capOrderIntegral ε j)) := by
  refine tendsto_finsetSum Finset.univ fun l _ => ?_
  apply (rise_limit (K.height_cap_coeff_integrable j ε l) (K.moment_measurable _) ?_).2
  filter_upwards [small_full hr l] with y hy hn
  exact K.moment_pos _ (hy (left_ne_zero_of_mul hn))

end MeasuredCut
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
