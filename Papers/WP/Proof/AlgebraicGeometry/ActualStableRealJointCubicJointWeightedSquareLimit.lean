import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicJointWeightedSquareHeight

/-! Exhaust both positive physical moments at the two prescribed scales. -/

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

variable {hr} {t : Fin n} {a : ℝ} (K : MeasuredCut hr t a) (E : FixedClosed hr)

local notation "W₂" => heightWeight (hr := hr)

theorem weighted_square_limit {u : Fin n} {b : ℝ} (L : MeasuredCut hr u b)
    (hK : ActualReflection hr₁ K.J) (hL : ActualReflection hr₁ L.J)
    (hc : ∀ i, ContinuousOn (E.form i) ((Y₀).chart i))
    (τ : Equiv.Perm (Fin (n + 1))) (ε : ℝ) :
    Tendsto (K.weightedSquareMass E τ u ε) (𝓝[>] 0) (𝓝 (K.fixedSquareMass E ε)) := by
  have ht : Tendsto (fun s : ℝ => s ^ 2) (𝓝[>] 0) (𝓝 0) := by
    simpa only [id_eq, zero_pow (by decide : 2 ≠ 0)] using
      (tendsto_id.mono_right nhdsWithin_le_nhds : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0)).pow 2
  change Tendsto (fun s => ∑ l, ∫ y, K.weightedSquareDensity E τ u ε s l y) _
    (𝓝 (∑ l, ∫ y, K.fixedSquareDensity E ε l y))
  refine tendsto_finsetSum Finset.univ fun l _ => ?_
  have hi := K.fixed_square_integrable E hc ε l
  refine tendsto_integral_filter_of_dominated_convergence (fun y => ‖K.fixedSquareDensity E ε l y‖)
    (Eventually.of_forall fun s =>
      (K.weighted_square_integrable E τ u hc ε s l).aestronglyMeasurable)
    (Eventually.of_forall fun s => Eventually.of_forall (K.weighted_square_norm E τ u ε s l))
    hi.norm ?_
  filter_upwards [small_full hr l] with y hy
  apply tendsto_const_nhds.congr'
  by_cases hw : ((V₀).normalized S₀ l).realWeight y = 0
  · filter_upwards with s
    simp only [weightedSquareDensity,fixedSquareDensity,hw,zero_mul,mul_zero]
  have h₁ := K.other_positive L hK hL τ _ (hy hw)
  have h₂ := K.moment_pos _ (hy hw)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (half_pos h₁)),
    ht.eventually (gt_mem_nhds (half_pos h₂))] with s hs hs₁ hs₂
  change 0 < s at hs
  change s < K.otherMoment τ u (i₀ l) y / 2 at hs₁
  change s ^ 2 < K.moment (i₀ l) y / 2 at hs₂
  rw [weightedSquareDensity,rise_right hs (show 2 * s ≤ K.otherMoment τ u (i₀ l) y by linarith),
    rise_right (pow_pos hs 2) (show 2 * s ^ 2 ≤ K.moment (i₀ l) y by linarith),
    one_mul,one_mul]

end MeasuredCut
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
