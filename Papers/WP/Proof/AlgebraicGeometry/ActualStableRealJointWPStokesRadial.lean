import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPStokesMass

/-! The angular derivative of the error term may tend to zero with no rate. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter MeasureTheory Set Metric InnerProductSpace
open scoped ContDiff Topology Real

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.PuncturedStokes

open ComplexEtale.Pieces.Moving ComplexEtale.Pieces.Moving.FibreIntegral Plane
open Physical.Liouville.Puncture

local notation "Ω" => ℂ → ℂ →L[ℝ] ℝ

local notation "P₀" => Physical.Liouville.Puncture.profile
local notation "A" n:max => annulus ((n : ℝ) + 1)
local notation "U" => ball (0 : ℂ) 1

theorem localize {r : ℝ} (hr : 0 < r) (hu : r ≤ 1) (f : ℂ → ℝ) :
    ∀ᶠ m in atTop, (∫ z in ball (0 : ℂ) r, radial m z * f z) =
      ∫ z in U, radial m z * f z := by
  filter_upwards [radial_vanish hr] with m h
  rw [← integral_indicator measurableSet_ball, ← integral_indicator measurableSet_ball]
  apply integral_congr_ae
  filter_upwards with z
  by_cases hz : z ∈ ball (0 : ℂ) r
  · rw [indicator_of_mem hz, indicator_of_mem (ball_subset_ball hu hz)]
  rw [indicator_of_notMem hz]
  by_cases he : z ∈ U
  · rw [indicator_of_mem he, h z he hz, zero_mul]
  rw [indicator_of_notMem he]

theorem radial_local {r : ℝ} (hr : 0 < r) (hu : r ≤ 1) :
    ∀ᶠ m in atTop, (∫ z in ball (0 : ℂ) r, radial m z) = 2 * π := by
  filter_upwards [localize hr hu (fun _ => 1)] with m h
  simpa only [mul_one, radial_mass] using h

theorem radial_error {r : ℝ} (hr : 0 < r) (hu : r ≤ 1)
    {f : ℂ → ℝ} (hf : Tendsto f (𝓝[≠] 0) (𝓝 0)) :
    Tendsto (fun m => ∫ z in ball (0 : ℂ) r, radial m z * f z) atTop (𝓝 0) := by
  obtain ⟨B, hB, h⟩ := radial_abs
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let η := ε / 2 / B
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨δ, hδ, hd⟩ := Metric.mem_nhdsWithin_iff.mp (hf (ball_mem_nhds 0 hη))
  filter_upwards [radial_vanish hδ, localize hr hu f] with m hm he
  rw [dist_zero_right, he]
  have hk : IntegrableOn (fun z => |radial m z| * η) U :=
    (radial_int m).abs.mul_const η
  apply lt_of_le_of_lt (norm_integral_le_of_norm_le hk ?_) ?_
  · have hn : ∀ᵐ z : ℂ, z ≠ 0 := by rw [ae_iff]; simp
    filter_upwards [ae_restrict_mem measurableSet_ball, ae_restrict_of_ae hn] with z hz hn'
    by_cases hs : z ∈ ball (0 : ℂ) δ
    · rw [norm_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp (hd ⟨hs, hn'⟩)).le (abs_nonneg _)
    simp [hm z hz hs]
  rw [integral_mul_const]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right (h m) hη.le)
  unfold η
  rw [mul_div_cancel₀ _ hB.ne']
  linarith

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.PuncturedStokes
