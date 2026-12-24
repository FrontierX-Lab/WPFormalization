import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckWaistHeightUniform
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckWaistBridgeContinuous
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutAngleRadialBand

/-! The height derivative paired with the fixed collision angle on positive moment levels. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open WP.Geometry.Cohomology Filter
open scoped _root_.Topology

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
local notation "V" => RealModel d₀
local notation "b₀" => Fin (Exists.choose (finite hr))
local notation "i₀" b:max => Cutoff.target (FiniteCover.piece V₀ b)

open Physical OpenSmoothChartArrows MeasureTheory WP.External Weak

namespace MeasuredCut

variable {hr} {t : Fin n} {a : ℝ} (K : MeasuredCut hr t a)

open Boundary SmoothCurves Physical.Weak.Annuli

local notation "hr₁" => stable_succ hr
local notation "W₀" => exceptionWeight (baseCover hr) V₀ (markedProjection hr)

theorem fade_side_chart (b ε : ℝ) {s : ℝ} (hs : 0 < s) (l : b₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ ((V₀).piece l).realSupport, y ∈ interior hr (i₀ l) →
      s ≤ K.moment (i₀ l) y →
        ‖b • (-(localized hr t ε).curvature.val (i₀ l) y)‖ ≤ C ∧
        ‖b • collisionAngular hr t ε (i₀ l) y‖ ≤ C := by
  obtain ⟨δ, hδ, hd⟩ := ((K.radial_band hs).and self_mem_nhdsWithin).exists
  change 0 < δ at hd
  let U := ((V₀).piece l).realSupport ∩ (K.capCore δ (i₀ l))ᶜ
  have hc : IsCompact U :=
    ((V₀).piece l).compactReal.inter_right (K.core_open δ _).isClosed_compl
  have ht : ContinuousOn (fun y => b • (-(localized hr t ε).curvature.val (i₀ l) y)) U :=
    (((localized hr t ε).curvature.property.1 _).continuousOn.neg.const_smul b).mono
      (fun _ hy => ((V₀).piece l).inside hy.1)
  have hu : ContinuousOn (fun y => b • collisionAngular hr t ε (i₀ l) y) U := by
    intro y hy
    have hi : y ∈ (Y₀).chart (i₀ l) := ((V₀).piece l).inside hy.1
    have hn : (sectionAt hr t).coord (i₀ l) y ≠ 0 := by
      intro hz
      apply hy.2
      refine ⟨hi, show (W₀ t).squared (sectionAt hr t) (i₀ l) y < δ / 4 from ?_⟩
      simpa [Collision.Weight.squared, hz] using (show 0 < δ / 4 by positivity)
    exact (((W₀ t).angle_smooth (sectionAt hr t) (localized hr t ε) hi hn).const_smul
      b).continuousAt.continuousWithinAt
  obtain ⟨B, hB⟩ := hc.exists_bound_of_continuousOn ht
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn hu
  refine ⟨max 0 (max B C), le_max_left _ _, fun y hy hi hm => ?_⟩
  have hy' : y ∈ U := by
    refine ⟨hy, fun h => ?_⟩
    exact one_ne_zero ((hδ _ _ hi hm).symm.trans (K.radial_low hd h))
  exact ⟨(hB y hy').trans (le_max_of_le_right (le_max_left _ _)),
    (hC y hy').trans (le_max_of_le_right (le_max_right _ _))⟩

variable (H : Height (stable_succ hr))

/-- The side term in the Stokes test with a proper height and a moment cutoff. -/
def fadeSide (R b ε : ℝ) (u : ℝ → ℝ) (l : b₀) (y : V) : ℝ :=
  let i := i₀ l
  ((V₀).normalized S₀ l).realWeight y *
    (u (K.moment i y) * Weak.flux (K.N.metrics.curvature 0 i y)
      (b • (-(localized hr t ε).curvature.val i y)) (b • collisionAngular hr t ε i y)
      (fderiv ℝ (heightWeight (hr := hr) H R i) y))

theorem fade_side_bound (hN : GoodPotential hr₁ K.N) (hb : K.HeightBound H)
    (b ε : ℝ) {u : ℝ → ℝ} {s C : ℝ} (hs : 0 < s)
    (hz : ∀ z, z ≤ s → u z = 0) (hm : ∀ z, ‖u z‖ ≤ C) (l : b₀) :
    ∃ B : V → ℝ, Integrable B ∧ ∀ᶠ R in atTop,
      ∀ᵐ y, ‖K.fadeSide H R b ε u l y‖ ≤ B y := by
  obtain ⟨D, hD, ht⟩ := K.fade_side_chart b ε hs l
  obtain ⟨B, hi, hp, hh⟩ := hb l (1 + D ^ 2 + D) (by positivity)
  obtain ⟨L, hL⟩ := ((V₀).piece l).compactReal.exists_bound_of_continuousOn
    ((V₀).normalized S₀ l).smoothReal.continuous.continuousOn
  refine ⟨_, (hi.const_mul C).const_mul |L|, ?_⟩
  filter_upwards [K.height_radial H hN] with R hR
  filter_upwards [small_full hr l] with y hy
  have hC : 0 ≤ C := (norm_nonneg _).trans (hm 0)
  have hn : 0 ≤ |L| * (C * B y) := mul_nonneg (abs_nonneg _) (mul_nonneg hC (hp y))
  by_cases hw : ((V₀).normalized S₀ l).realWeight y = 0
  · simpa only [fadeSide, hw, zero_mul, norm_zero] using hn
  rcases le_or_gt (K.moment (i₀ l) y) s with h | h
  · simpa only [fadeSide, hz _ h, zero_mul, mul_zero, norm_zero] using hn
  have hs' : y ∈ ((V₀).piece l).realSupport := ((V₀).normalized S₀ l).supportReal hw
  obtain ⟨hA, hβ⟩ := ht y hs' (hy hw) h.le
  have he := heightEnergy_control (hy hw).2 (hN.1 _ _ (hy hw).2) (H.value (i₀ l))
  have he' := fun z => (sq_nonneg _).trans (he.1 z)
  rw [fadeSide, norm_mul, norm_mul, ← localized_flux]
  refine mul_le_mul ((hL _ hs').trans (le_abs_self _)) ?_
    (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (abs_nonneg _)
  refine mul_le_mul (hm _) ?_ (norm_nonneg _) hC
  exact hh _ ⟨hs', (hy hw).2⟩ _ _ _
    (he.2.2.mono he' (by linarith [sq_nonneg D]))
    ((Controlled.bounded he.1 hA).mono he' (by linarith [sq_nonneg D]))
    ((Controlled.radial he.1 (hR _ _ (hy hw)) hβ).mono he' (by linarith))

end MeasuredCut
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
