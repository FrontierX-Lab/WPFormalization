import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicJointFixedWeightFirst
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicJointWeight

/-! The other physical cutoff and its contribution to first order at the smaller scale. -/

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

def fixedFirstBend (ε r : ℝ) (l : b₀) (y : V) :=
  let i := i₀ l
  let w := ((V₀).normalized S₀ l).realWeight y
  let D := fixedBend (K.N.metrics.curvature 0 i y) (E.form i y)
    (-(localized hr t ε).curvature.val i y)
    (collisionAngular hr t ε i y) (fderiv ℝ (G.value i) y) 2
  deriv (rise r) (K.moment i y) * (w * D 0) -
    2 * (rise r (K.moment i y) * (w * D 1))

theorem fixed_weight_first_split (ε r : ℝ) (l : b₀) (y : V) :
    K.fixedWeightFirstTerm E G ε r l y =
      G.value (i₀ l) y * K.fixedFirstTerm E ε r l y + K.fixedFirstBend E G ε r l y := by
  dsimp only [fixedWeightFirstTerm, fixedWeightPowerTerm, fixedFirstTerm, fixedFirstBend]
  ring

def fixedOtherRise
    {u : Fin n} {b : ℝ} (L : MeasuredCut hr u b)
    (hK : ActualReflection hr₁ K.J) (hL : ActualReflection hr₁ L.J)
    (τ : Equiv.Perm (Fin (n + 1))) {s : ℝ} (hs : 0 < s) (hu : 3 * s ≤ b / 4)
   : CrossWeight hr :=
  let h := (cross_rise_profile hs hu 0).choose_spec.choose_spec
  K.jointProfile L hK hL τ (order_rise_smooth s 0) h.2.2 h.2.1

theorem fixed_other_rise_value
    {u : Fin n} {b : ℝ} (L : MeasuredCut hr u b)
    (hK : ActualReflection hr₁ K.J) (hL : ActualReflection hr₁ L.J)
    (τ : Equiv.Perm (Fin (n + 1))) {s : ℝ} (hs : 0 < s) (hu : 3 * s ≤ b / 4)
   (i : J₀) :
    (K.fixedOtherRise L hK hL τ hs hu).value i = rise s ∘ K.otherMoment τ u i := by
  change iteratedDeriv 0 (rise s) ∘ K.otherMoment τ u i = _
  rw [iteratedDeriv_zero]

theorem fixed_other_rise_deriv
    {u : Fin n} {b : ℝ} (L : MeasuredCut hr u b)
    (hK : ActualReflection hr₁ K.J) (hL : ActualReflection hr₁ L.J)
    (τ : Equiv.Perm (Fin (n + 1))) {s : ℝ} (hs : 0 < s) (hu : 3 * s ≤ b / 4)
   (i : J₀) {y : V} (hy : y ∈ interior hr i) :
    fderiv ℝ ((K.fixedOtherRise L hK hL τ hs hu).value i) y =
      deriv (rise s) (K.otherMoment τ u i y) • fderiv ℝ (K.otherMoment τ u i) y := by
  let h := (cross_rise_profile hs hu 0).choose_spec.choose_spec
  have he := K.joint_profile_deriv L hK hL τ (order_rise_smooth s 0) h.2.2 h.2.1 i hy
  exact he.trans (by rw [iteratedDeriv_zero])

theorem fixed_other_first_limit
    {u : Fin n} {b : ℝ} (L : MeasuredCut hr u b)
    (hK : ActualReflection hr₁ K.J) (hL : ActualReflection hr₁ L.J)
    (τ : Equiv.Perm (Fin (n + 1))) {s : ℝ} (hs : 0 < s) (hu : 3 * s ≤ b / 4)
   (hE : E.ChartBounded)
    (hN : GoodPotential hr₁ K.N) (hb : K.HeightBound H)
    (hd : 1 < d₀) (ε : ℝ) (hv : 3 * s ^ 2 ≤ a / 4) :
    let W := K.fixedOtherRise L hK hL τ hs hu
    (∀ᶠ R in atTop, ∀ l, Integrable fun y => (W₂) H R (i₀ l) y *
      (W.value (i₀ l) y * K.fixedFirstTerm E ε (s ^ 2) l y +
        K.fixedFirstBend E W ε (s ^ 2) l y)) ∧
    Tendsto (fun R => ∑ l, ∫ y, (W₂) H R (i₀ l) y *
      (W.value (i₀ l) y * K.fixedFirstTerm E ε (s ^ 2) l y +
        K.fixedFirstBend E W ε (s ^ 2) l y)) atTop (𝓝 0) := by
  intro W
  simp_rw [← K.fixed_weight_first_split]
  exact K.fixed_weight_first_limit E W H hE hN hb hd ε (pow_pos hs 2) hv

end MeasuredCut
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
