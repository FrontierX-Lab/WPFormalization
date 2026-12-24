import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicHighTailSum
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicHighVanish

/-! Stokes at the full background form before extracting the other axes. -/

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

def manyTerm (k : ℕ) (ε : ℝ) (u : ℝ → ℝ) (l : b₀) (y : V) :=
  let i := i₀ l
  let w := ((V₀).normalized S₀ l).realWeight y
  let Q := K.N.metrics.curvature 0 i y + E.form i y
  let T := -(localized hr t ε).curvature.val i y
  let β := collisionAngular hr t ε i y
  let x := K.moment i y
  G.value i y * (deriv u x * (w * bendCoeff Q T β (fderiv ℝ (K.moment i) y) k) +
    u x * (w * orderVolume Q T (k + 1))) +
    u x * (w * bendCoeff Q T β (fderiv ℝ (G.value i) y) k)

theorem many_term_limit (hE : E.ChartBounded)
    (hN : GoodPotential hr₁ K.N) (hb : K.HeightBound H)
    {k : ℕ} (hk : k < d₀) (ε : ℝ) {u : ℝ → ℝ} (hu : ContDiff ℝ 1 u)
    {s C c : ℝ} (hs : 0 < s) (hz : ∀ z, z ≤ s → u z = 0) (hm : ∀ z, ‖u z‖ ≤ C)
    (hc : ∀ z, a / 4 ≤ z → u z = c) :
    (∀ᶠ R in atTop, ∀ l, Integrable fun y =>
      (W₂) H R (i₀ l) y * K.manyTerm E G k ε u l y) ∧
    Tendsto (fun R => ∑ l, ∫ y, (W₂) H R (i₀ l) y * K.manyTerm E G k ε u l y)
      atTop (𝓝 0) := by
  obtain ⟨hi,ht⟩ := K.fixed_weight_edge_limit E G H hE hN hb 1 ε hu.continuous hs hz hm hk
  have he (R : ℝ) (l : b₀) (y : V) :
      (W₂) H R (i₀ l) y * K.manyTerm E G k ε u l y =
      K.fixedWeightBalance E G H R 1 k ε u l y -
        G.value (i₀ l) y * K.fixedEdge E H R 1 k ε u l y := by
    simp only [manyTerm,fixedWeightBalance,fixedBalance,fixedFlux,K.fixed_coeff_order E 1 hk,
      fixedBackground, Pi.add_apply,one_smul]
    ring
  simp_rw [he]
  constructor
  · filter_upwards [hi,eventually_gt_atTop (0 : ℝ)] with R hR hp l
    exact ((K.fixed_weight_balance E G H hp 1 hk ε hu hc).1 l).sub (hR l)
  have ht' := ht.neg
  rw [neg_zero] at ht'
  refine ht'.congr' ?_
  filter_upwards [hi,eventually_gt_atTop (0 : ℝ)] with R hR hp
  obtain ⟨hb',hb₀⟩ := K.fixed_weight_balance E G H hp 1 hk ε hu hc
  simp_rw [fun l => integral_sub (hb' l) (hR l)]
  rw [Finset.sum_sub_distrib,hb₀,zero_sub]

end MeasuredCut
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
