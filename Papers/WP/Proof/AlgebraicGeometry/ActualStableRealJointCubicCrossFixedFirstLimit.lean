import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicCrossFixedLimit
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicCrossFixedFirst
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicCrossFluxSum

/-! First-order Stokes at fixed square curvature with the proper-height term removed. -/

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

theorem fixed_rise_limit (hE : E.ChartBounded)
    (hN : GoodPotential hr₁ K.N) (hb : K.HeightBound H)
    (p : ℕ) {k : ℕ} (hk : k < d₀) (ε : ℝ) {s : ℝ} (hs : 0 < s) (hu : 3 * s ≤ a / 4)
    (r : ℕ) :
    (∀ᶠ R in atTop, ∀ l, Integrable fun y =>
      (W₂) H R (i₀ l) y * K.fixedPowerTerm E p k ε (iteratedDeriv r (rise s)) l y) ∧
    Tendsto (fun R => ∑ l, ∫ y, (W₂) H R (i₀ l) y *
      K.fixedPowerTerm E p k ε (iteratedDeriv r (rise s)) l y) atTop (𝓝 0) := by
  obtain ⟨_,_,hz,hm,hc⟩ := cross_rise_profile hs hu r
  exact K.fixed_power_limit E H hE hN hb p hk ε (order_rise_smooth s r) (half_pos hs) hz hm hc

def fixedFirstTerm (ε s : ℝ) (l : b₀) (y : V) :=
  K.fixedPowerTerm E 2 0 ε (deriv (rise s)) l y -
    2 * K.fixedPowerTerm E 2 1 ε (rise s) l y

theorem fixed_first_limit (hE : E.ChartBounded)
    (hN : GoodPotential hr₁ K.N) (hb : K.HeightBound H)
    (hd : 1 < d₀) (ε : ℝ) {s : ℝ} (hs : 0 < s) (hu : 3 * s ≤ a / 4) :
    (∀ᶠ R in atTop, ∀ l, Integrable fun y =>
      (W₂) H R (i₀ l) y * K.fixedFirstTerm E ε s l y) ∧
    Tendsto (fun R => ∑ l, ∫ y, (W₂) H R (i₀ l) y * K.fixedFirstTerm E ε s l y)
      atTop (𝓝 0) := by
  have h := K.fixed_rise_limit E H hE hN hb 2 (zero_lt_one.trans hd) ε hs hu 1
  have h' := K.fixed_rise_limit E H hE hN hb 2 hd ε hs hu 0
  simp only [iteratedDeriv_one,iteratedDeriv_zero] at h h'
  let A (R : ℝ) (l : b₀) (y : V) :=
    (W₂) H R (i₀ l) y * K.fixedPowerTerm E 2 0 ε (deriv (rise s)) l y
  let B (R : ℝ) (l : b₀) (y : V) :=
    (W₂) H R (i₀ l) y * K.fixedPowerTerm E 2 1 ε (rise s) l y
  have he (R : ℝ) (l : b₀) (y : V) :
      (W₂) H R (i₀ l) y * K.fixedFirstTerm E ε s l y =
      A R l y - 2 * B R l y := by
    rw [fixedFirstTerm,mul_sub,mul_left_comm _ (2 : ℝ)]
  simp_rw [he]
  constructor
  · filter_upwards [h.1,h'.1] with R ha hb' l
    exact (ha l).sub ((hb' l).const_mul 2)
  have ht := h.2.sub (h'.2.const_mul 2)
  rw [mul_zero,sub_zero] at ht
  refine ht.congr' ?_
  filter_upwards [h.1,h'.1] with R ha hb'
  unfold A B
  simp_rw [fun l => integral_sub (ha l) ((hb' l).const_mul 2),integral_const_mul]
  rw [Finset.sum_sub_distrib,← Finset.mul_sum]

end MeasuredCut
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
