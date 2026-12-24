import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicJointFixedWeightEdge
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicJointFixedWeightPower

/-! The coefficient in the weighted height edge tends to zero. -/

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

variable {hr} {t : Fin n} {a : ℝ} (K : MeasuredCut hr t a) (E : FixedClosed hr) (G : CrossWeight hr)
  (H : Height (stable_succ hr))

local notation "W₂" => heightWeight (hr := hr)

theorem fixed_weight_power_edge_limit (hE : E.ChartBounded)
    (hN : GoodPotential hr₁ K.N) (hb : K.HeightBound H)
    (p : ℕ) (ε : ℝ) {u : ℝ → ℝ} (hu : Continuous u) {s C : ℝ} (hs : 0 < s)
    (hz : ∀ z, z ≤ s → u z = 0) (hm : ∀ z, ‖u z‖ ≤ C) {k : ℕ} (hk : k < d₀) :
    (∀ᶠ R in atTop, ∀ l, Integrable fun y =>
      G.value (i₀ l) y * K.fixedPowerEdge E H R p k ε u l y) ∧
    Tendsto (fun R => ∑ l, ∫ y, G.value (i₀ l) y * K.fixedPowerEdge E H R p k ε u l y)
      atTop (𝓝 0) := by
  let F (R : ℝ) (j : Fin (d₀ + 1)) (l : b₀) (y : V) :=
    G.value (i₀ l) y * K.fixedEdge E H R (node j) k ε u l y
  have h := fun j : Fin (d₀ + 1) =>
    K.fixed_weight_edge_limit E G H hE hN hb (node j) ε hu hs hz hm hk
  have hi := eventually_all.mpr fun j => (h j).1
  have ht := tendsto_finsetSum Finset.univ fun j _ => ((h j).2).const_mul (fixedWeight p j)
  simp only [mul_zero, Finset.sum_const_zero] at ht
  have he (R : ℝ) (l : b₀) (y : V) :
      G.value (i₀ l) y * K.fixedPowerEdge E H R p k ε u l y =
        ∑ j, fixedWeight p j * F R j l y := by
    rw [K.fixed_power_edge_expand E H R p k ε u, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _
  simp_rw [he]
  refine ⟨hi.mono fun R hR => (finite_average (fixedWeight p) (F R) hR).1,ht.congr' ?_⟩
  exact hi.mono fun R hR => (finite_average (fixedWeight p) (F R) hR).2.symm

theorem fixed_weight_power_limit (hE : E.ChartBounded)
    (hN : GoodPotential hr₁ K.N) (hb : K.HeightBound H)
    (p : ℕ) {k : ℕ} (hk : k < d₀) (ε : ℝ) {u : ℝ → ℝ} (hu : ContDiff ℝ 1 u)
    {s C c : ℝ} (hs : 0 < s) (hz : ∀ z, z ≤ s → u z = 0) (hm : ∀ z, ‖u z‖ ≤ C)
    (hc : ∀ z, a / 4 ≤ z → u z = c) :
    (∀ᶠ R in atTop, ∀ l, Integrable fun y =>
      (W₂) H R (i₀ l) y * K.fixedWeightPowerTerm E G p k ε u l y) ∧
    Tendsto (fun R => ∑ l, ∫ y, (W₂) H R (i₀ l) y * K.fixedWeightPowerTerm E G p k ε u l y)
      atTop (𝓝 0) := by
  obtain ⟨hi,ht⟩ := K.fixed_weight_power_edge_limit E G H hE hN hb p ε hu.continuous hs hz hm hk
  have he (R : ℝ) (l : b₀) (y : V) :
      (W₂) H R (i₀ l) y * K.fixedWeightPowerTerm E G p k ε u l y =
      K.fixedWeightPowerBalance E G H R p k ε u l y -
        G.value (i₀ l) y * K.fixedPowerEdge E H R p k ε u l y := by
    rw [fixedWeightPowerBalance, add_sub_cancel_right]
  simp_rw [he]
  constructor
  · filter_upwards [hi,eventually_gt_atTop (0 : ℝ)] with R hR hp l
    exact ((K.fixed_weight_power_balance E G H hp p hk ε hu hc).1 l).sub (hR l)
  have ht' := ht.neg
  rw [neg_zero] at ht'
  refine ht'.congr' ?_
  filter_upwards [hi,eventually_gt_atTop (0 : ℝ)] with R hR hp
  obtain ⟨hb',hb₀⟩ := K.fixed_weight_power_balance E G H hp p hk ε hu hc
  simp_rw [fun l => integral_sub (hb' l) (hR l)]
  rw [Finset.sum_sub_distrib,hb₀,zero_sub]

end MeasuredCut
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
