import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicCrossFixedSquare
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicFadeSideLimit

/-! A fixed perturbation only changes the chart constant controlling the height derivative. -/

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


open SmoothCurves Physical.Weak.Annuli

variable (E : FixedClosed hr)

def FixedClosed.ChartBounded : Prop :=
  ∀ l : b₀, ∃ M : ℝ, 0 ≤ M ∧ ∀ y ∈ ((V₀).piece l).realSupport, y ∈ interior hr (i₀ l) →
    ‖E.form (i₀ l) y‖ ≤ M

theorem FixedClosed.chartBounded_of_continuous
    (hc : ∀ i, ContinuousOn (E.form i) ((Y₀).chart i)) : E.ChartBounded := by
  intro l
  obtain ⟨M,hM⟩ := ((V₀).piece l).compactReal.exists_bound_of_continuousOn
    ((hc _).mono (fun _ hy => ((V₀).piece l).inside hy))
  exact ⟨|M|,abs_nonneg _,fun y hy _ => (hM y hy).trans (le_abs_self _)⟩

theorem fixed_collision_bounded (t : Fin n) (ε : ℝ) :
    (fixedCollision hr t ε).ChartBounded :=
  FixedClosed.chartBounded_of_continuous _ fun i =>
    ((localized hr t ε).curvature.property.1 i).continuousOn.neg

variable (H : Height (stable_succ hr))

def fixedSide (R z b ε : ℝ) (u : ℝ → ℝ) (l : b₀) (y : V) : ℝ :=
  let i := i₀ l
  ((V₀).normalized S₀ l).realWeight y *
    (u (K.moment i y) * Weak.flux (K.fixedBackground E z i y)
      (b • (-(localized hr t ε).curvature.val i y)) (b • collisionAngular hr t ε i y)
      (fderiv ℝ (heightWeight (hr := hr) H R i) y))

theorem fixed_side_bound (hE : E.ChartBounded)
    (hN : GoodPotential hr₁ K.N) (hb : K.HeightBound H)
    (z b ε : ℝ) {u : ℝ → ℝ} {s C : ℝ} (hs : 0 < s)
    (hz : ∀ z, z ≤ s → u z = 0) (hm : ∀ z, ‖u z‖ ≤ C) (l : b₀) :
    ∃ B : V → ℝ, Integrable B ∧ ∀ᶠ R in atTop,
      ∀ᵐ y, ‖K.fixedSide E H R z b ε u l y‖ ≤ B y := by
  obtain ⟨D, hD, ht⟩ := K.fade_side_chart b ε hs l
  obtain ⟨M,hM,hμ⟩ := hE l
  have hM' : 0 ≤ ‖z‖ * M := by positivity
  obtain ⟨B, hi, hp, hh⟩ := hb l (1 + D ^ 2 + D + ‖z‖ * M) (by positivity)
  obtain ⟨L, hL⟩ := ((V₀).piece l).compactReal.exists_bound_of_continuousOn
    ((V₀).normalized S₀ l).smoothReal.continuous.continuousOn
  refine ⟨_, (hi.const_mul C).const_mul |L|, ?_⟩
  filter_upwards [K.height_radial H hN] with R hR
  filter_upwards [small_full hr l] with y hy
  have hC : 0 ≤ C := (norm_nonneg _).trans (hm 0)
  have hn : 0 ≤ |L| * (C * B y) := mul_nonneg (abs_nonneg _) (mul_nonneg hC (hp y))
  by_cases hw : ((V₀).normalized S₀ l).realWeight y = 0
  · simpa only [fixedSide, hw, zero_mul, norm_zero] using hn
  rcases le_or_gt (K.moment (i₀ l) y) s with h | h
  · simpa only [fixedSide, hz _ h, zero_mul, mul_zero, norm_zero] using hn
  have hs' : y ∈ ((V₀).piece l).realSupport := ((V₀).normalized S₀ l).supportReal hw
  obtain ⟨hA, hβ⟩ := ht y hs' (hy hw) h.le
  have he := heightEnergy_control (hy hw).2 (hN.1 _ _ (hy hw).2) (H.value (i₀ l))
  have he' := fun z => (sq_nonneg _).trans (he.1 z)
  rw [fixedSide, norm_mul, norm_mul, ← localized_flux]
  refine mul_le_mul ((hL _ hs').trans (le_abs_self _)) ?_
    (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (abs_nonneg _)
  refine mul_le_mul (hm _) ?_ (norm_nonneg _) hC
  have hq := he.2.2.add ((Controlled.bounded he.1 (hμ y hs' (hy hw))).smul z)
  exact hh _ ⟨hs', (hy hw).2⟩ _ _ _
    (hq.mono he' (by linarith [sq_nonneg D]))
    ((Controlled.bounded he.1 hA).mono he' (by linarith [sq_nonneg D]))
    ((Controlled.radial he.1 (hR _ _ (hy hw)) hβ).mono he' (by linarith))

end MeasuredCut
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
