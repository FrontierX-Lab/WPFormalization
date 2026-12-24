import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicHighFirstData

/-! Weighted balance with an arbitrary slow degree and its height cutoffs. -/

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

variable {hr} {t : Fin n} {a : ℝ} (K : MeasuredCut hr t a) (G : CrossWeight hr)

local notation "W₂" => heightWeight (hr := hr)

def highBend (p : ℕ) (ε s : ℝ) (l : b₀) (y : V) :=
  let i := i₀ l
  ∑ j ∈ Finset.range (p + 1), orderWeight j *
    (iteratedDeriv (p - j) (rise s) (K.moment i y) *
      (((V₀).normalized S₀ l).realWeight y *
        bendCoeff (K.N.metrics.curvature 0 i y) (-(localized hr t ε).curvature.val i y)
          (collisionAngular hr t ε i y) (fderiv ℝ (G.value i) y) j))

def highBandIntegral (H : Height hr₁) (p : ℕ) (ε s R : ℝ) :=
  ∑ l, ∫ y, (W₂) H R (i₀ l) y * (G.value (i₀ l) y * K.orderBandDefect ε p s l y)

def highBendIntegral (H : Height hr₁) (p : ℕ) (ε s R : ℝ) :=
  ∑ l, ∫ y, (W₂) H R (i₀ l) y * K.highBend G p ε s l y

def highCapMass (p : ℕ) (ε s : ℝ) :=
  ∑ l, ∫ y, G.value (i₀ l) y * (rise s (K.moment (i₀ l) y) * K.heightCapCoeff p ε l y)

def highBaseMass (p : ℕ) (s : ℝ) :=
  ∑ l, ∫ y, G.value (i₀ l) y * K.baseDensity (iteratedDeriv (p + 1) (rise s)) l y

theorem high_flux_balance (p : ℕ) (ε s : ℝ) (l : b₀) (y : V) :
    let i := i₀ l
    G.value i y * K.orderBandDefect ε p s l y + K.highBend G p ε s l y =
      (∑ j ∈ Finset.range (p + 1), orderWeight j *
        K.crossFluxTerm G j ε (iteratedDeriv (p - j) (rise s)) l y) +
      orderWeight p * (G.value i y * (rise s (K.moment i y) * K.heightCapCoeff p ε l y)) -
      G.value i y * K.baseDensity (iteratedDeriv (p + 1) (rise s)) l y := by
  intro i
  dsimp only [orderBandDefect, highBend, crossFluxTerm, i]
  rw [mul_add, mul_sub, Finset.mul_sum]
  simp only [mul_add, Finset.sum_add_distrib, mul_left_comm (G.value _ _) (orderWeight _)]
  ring

theorem high_base_height (H : Height hr₁) (p : ℕ) (s : ℝ) (l : b₀) :
    let g := fun y => G.value (i₀ l) y * K.baseDensity (iteratedDeriv (p + 1) (rise s)) l y
    Integrable g ∧ (∀ R, Integrable fun y => (W₂) H R (i₀ l) y * g y) ∧
      Tendsto (fun R => ∫ y, (W₂) H R (i₀ l) y * g y) atTop (𝓝 (∫ y, g y)) := by
  apply G.height_limit H l (K.base_integrable (order_rise_smooth s (p + 1)).continuous l)
  intro y hy
  have hw : (W₁).weight l y = 0 := hy
  simp only [baseDensity, hw, zero_mul, mul_zero]

theorem high_cap_height (H : Height hr₁) (p : ℕ) (ε s : ℝ) (l : b₀) :
    let g := fun y => G.value (i₀ l) y * (rise s (K.moment (i₀ l) y) * K.heightCapCoeff p ε l y)
    Integrable g ∧ (∀ R, Integrable fun y => (W₂) H R (i₀ l) y * g y) ∧
      Tendsto (fun R => ∫ y, (W₂) H R (i₀ l) y * g y) atTop (𝓝 (∫ y, g y)) := by
  have hc (z : ℝ) : ‖rise s z‖ ≤ 1 := by
    rw [rise, Real.norm_eq_abs, abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  apply G.height_limit H l (K.height_cap_volume_limit H p ε (rise_smooth s).continuous hc l).1
  intro y hy
  simp only [heightCapCoeff, hy, zero_mul, mul_zero]

theorem high_band_integrable (H : Height hr₁) (hN : GoodPotential hr₁ K.N)
    (hb : K.HeightBound H) {p : ℕ} (hd : p < d₀) (ε : ℝ) {s : ℝ}
    (hs : 0 < s) (hu : 3 * s ≤ a / 4) :
    ∀ᶠ R in atTop, ∀ l, Integrable fun y =>
      (W₂) H R (i₀ l) y * (G.value (i₀ l) y * K.orderBandDefect ε p s l y) := by
  have hc (z : ℝ) : ‖rise s z‖ ≤ 1 := by
    rw [rise, Real.norm_eq_abs, abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  filter_upwards [(K.sum_single_flux_limit H hN hb hd ε hs hu).1] with R hR l
  have hi : Integrable fun y => (W₂) H R (i₀ l) y * K.orderBandDefect ε p s l y := by
    have hg := (K.order_density_limit H s (p + 1) l).1 R
    have hk := (K.height_cap_volume_limit H p ε (rise_smooth s).continuous hc l).2.1 R
    apply (((hR l).sub hg).add (hk.const_mul (orderWeight p))).congr
    filter_upwards with y
    dsimp only [orderBandDefect, Pi.add_apply, Pi.sub_apply]
    ring
  have hz (y : V) (hy : ((V₀).normalized S₀ l).realWeight y = 0) :
      (W₂) H R (i₀ l) y * K.orderBandDefect ε p s l y = 0 := by
    rw [K.order_band_weight_zero hd ε s l y hy, mul_zero]
  apply (G.integrable_mul l hi hz).congr
  filter_upwards with y
  exact mul_left_comm _ _ _

end MeasuredCut
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
