import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicCrossFixedEdge

/-! The projected height derivative vanishes and the remaining two terms balance in the limit. -/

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


variable (E : FixedClosed hr) (H : Height (stable_succ hr))

theorem fixed_power_edge_expand (R : ℝ) (p k : ℕ) (ε : ℝ) (u : ℝ → ℝ) (l : b₀) :
    K.fixedPowerEdge E H R p k ε u l = fun y =>
      ∑ j : Fin (d₀ + 1), fixedWeight p j * K.fixedEdge E H R (node j) k ε u l y := by
  funext y
  simp only [fixedPowerEdge,fixedBend,fixedEdge,fixedBackground,Pi.add_apply,Pi.smul_apply,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem fixed_power_edge_limit (hE : E.ChartBounded)
    (hN : GoodPotential hr₁ K.N) (hb : K.HeightBound H)
    (p : ℕ) (ε : ℝ) {u : ℝ → ℝ} (hu : Continuous u) {s C : ℝ} (hs : 0 < s)
    (hz : ∀ z, z ≤ s → u z = 0) (hm : ∀ z, ‖u z‖ ≤ C) {k : ℕ} (hk : k < d₀) :
    (∀ᶠ R in atTop, ∀ l, Integrable (K.fixedPowerEdge E H R p k ε u l)) ∧
      Tendsto (fun R => ∑ l, ∫ y, K.fixedPowerEdge E H R p k ε u l y) atTop (𝓝 0) := by
  have h := fun j : Fin (d₀ + 1) =>
    K.fixed_edge_limit E H hE hN hb (node j) ε hu hs hz hm hk
  have hi := eventually_all.mpr fun j => (h j).1
  have ht := tendsto_finsetSum Finset.univ fun j _ => ((h j).2).const_mul (fixedWeight p j)
  simp only [mul_zero,Finset.sum_const_zero] at ht
  simp_rw [K.fixed_power_edge_expand E H _ p k ε u]
  refine ⟨hi.mono fun R hR => (finite_average (fixedWeight p)
    (fun j => K.fixedEdge E H R (node j) k ε u) hR).1,ht.congr' ?_⟩
  exact hi.mono fun R hR => (finite_average (fixedWeight p)
    (fun j => K.fixedEdge E H R (node j) k ε u) hR).2.symm

def fixedPowerTerm (p k : ℕ) (ε : ℝ) (u : ℝ → ℝ) (l : b₀) (y : V) :=
  K.fixedPowerFlux E p k ε u l y -
    u (K.moment (i₀ l) y) * K.fixedPowerCoeff E p k ε l y

theorem fixed_power_limit (hE : E.ChartBounded)
    (hN : GoodPotential hr₁ K.N) (hb : K.HeightBound H)
    (p : ℕ) {k : ℕ} (hk : k < d₀) (ε : ℝ) {u : ℝ → ℝ} (hu : ContDiff ℝ 1 u)
    {s C c : ℝ} (hs : 0 < s) (hz : ∀ z, z ≤ s → u z = 0) (hm : ∀ z, ‖u z‖ ≤ C)
    (hc : ∀ z, a / 4 ≤ z → u z = c) :
    (∀ᶠ R in atTop, ∀ l, Integrable fun y =>
      (W₂) H R (i₀ l) y * K.fixedPowerTerm E p k ε u l y) ∧
    Tendsto (fun R => ∑ l, ∫ y, (W₂) H R (i₀ l) y * K.fixedPowerTerm E p k ε u l y)
      atTop (𝓝 0) := by
  obtain ⟨hi,ht⟩ := K.fixed_power_edge_limit E H hE hN hb p ε hu.continuous hs hz hm hk
  have he (R : ℝ) (l : b₀) (y : V) :
      (W₂) H R (i₀ l) y * K.fixedPowerTerm E p k ε u l y =
      K.fixedPowerBalance E H R p k ε u l y - K.fixedPowerEdge E H R p k ε u l y := by
    rw [fixedPowerTerm,fixedPowerBalance,mul_sub,sub_right_comm,add_sub_cancel_right]
  simp_rw [he]
  constructor
  · filter_upwards [hi,eventually_gt_atTop (0 : ℝ)] with R hR hp l
    exact ((K.fixed_power_balance E H hp p hk ε hu hc).1 l).sub (hR l)
  have ht' := ht.neg
  rw [neg_zero] at ht'
  refine ht'.congr' ?_
  filter_upwards [hi,eventually_gt_atTop (0 : ℝ)] with R hR hp
  obtain ⟨hb',hb₀⟩ := K.fixed_power_balance E H hp p hk ε hu hc
  simp_rw [fun l => integral_sub (hb' l) (hR l)]
  rw [Finset.sum_sub_distrib,hb₀,zero_sub]

end MeasuredCut
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
