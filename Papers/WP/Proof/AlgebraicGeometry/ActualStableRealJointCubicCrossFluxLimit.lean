import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicCrossFluxProjection
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicCrossFluxEdge

/-! Exhaust the height in the single weighted moment identity. -/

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


theorem cross_flux_limit (G : CrossWeight hr) (H : Height hr₁)
    (hN : GoodPotential hr₁ K.N) (hb : K.HeightBound H)
    {k : ℕ} (hk : k < d₀) (ε : ℝ) {u : ℝ → ℝ} (hu : ContDiff ℝ 1 u)
    {s C c : ℝ} (hs : 0 < s) (hz : ∀ z, z ≤ s → u z = 0) (hm : ∀ z, ‖u z‖ ≤ C)
    (hc : ∀ z, a / 4 ≤ z → u z = c) :
    (∀ᶠ R in atTop, ∀ l, Integrable fun y =>
      (W₂) H R (i₀ l) y * K.crossFluxTerm G k ε u l y) ∧
    Tendsto (fun R => ∑ l, ∫ y, (W₂) H R (i₀ l) y * K.crossFluxTerm G k ε u l y)
      atTop (𝓝 0) := by
  obtain ⟨hi,ht⟩ := K.cross_edge_limit G H hN hb ε hu.continuous hs hz hm hk
  have he (R : ℝ) (l : b₀) (y : V) :
      (W₂) H R (i₀ l) y * K.crossFluxTerm G k ε u l y =
      K.crossFluxBalance G H R k ε u l y - G.value (i₀ l) y * K.heightCapEdge H R k ε u l y := by
    rw [crossFluxBalance,add_sub_cancel_right]
  simp_rw [he]
  constructor
  · filter_upwards [hi,eventually_gt_atTop (0 : ℝ)] with R hR hp l
    exact ((K.cross_flux_balance G H hp hk ε hu hc).1 l).sub (hR l)
  have ht' := ht.neg
  rw [neg_zero] at ht'
  refine ht'.congr' ?_
  filter_upwards [hi,eventually_gt_atTop (0 : ℝ)] with R hR hp
  obtain ⟨hb',hb₀⟩ := K.cross_flux_balance G H hp hk ε hu hc
  simp_rw [fun l => integral_sub (hb' l) (hR l)]
  rw [Finset.sum_sub_distrib,hb₀,zero_sub]

end MeasuredCut
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
