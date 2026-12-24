import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealOneMarkedExhaustion

/-! Dominated convergence on the two coefficient discs. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.OneMarked

open ComplexEtale StableMarkedFamilyOver
local notation "K" => Spec (CommRingCat.of ℂ)
local notation "X₁" => Spec (CommRingCat.of (Polynomial ℂ))

open Pieces Filter
open scoped _root_.Topology ContDiff
variable (f : Frame)

open MeasureTheory
variable (R : (fullPieces f).Pairs)

theorem limit_weight (k : Fin 2) (c : ℝ) (G : RealModel 1 → ℝ) (hG : Integrable G)
    (hc : ∀ x : Model 1, x ≠ 0 → ∀ᶠ n in atTop, ((exhaustion f n).normalized R k).weight x = c) :
    Tendsto (fun n => ∫ z, ((exhaustion f n).normalized R k).realWeight z * G z) atTop
      (𝓝 (c * ∫ z, G z)) := by
  rw [← integral_const_mul]
  apply tendsto_integral_of_dominated_convergence (fun z => ‖G z‖)
  · intro n
    exact ((Cutoff.smoothReal _).continuous.aestronglyMeasurable.mul hG.aestronglyMeasurable)
  · exact hG.norm
  · intro n
    filter_upwards with z
    rw [norm_mul]
    apply mul_le_of_le_one_left (norm_nonneg _)
    change ‖((exhaustion f n).normalized R k).weight (complexify 1 z)‖ ≤ 1
    rw [Real.norm_of_nonneg (((exhaustion f n).normalized R k).nonneg _)]
    exact normalized_weight_le f R _ _ _
  · have han : ∀ᵐ z : RealModel 1, z ≠ 0 := by
      rw [ae_iff]
      simp
    filter_upwards [han] with z hz
    have he : complexify 1 z ≠ 0 := (map_ne_zero_iff _ (complexify 1).injective).mpr hz
    apply tendsto_const_nhds.congr'
    filter_upwards [hc _ he] with n hn
    exact congrArg (· * G z) hn.symm

theorem limit_sum (A B : RealModel 1 → ℝ) (ha : Integrable A) (hb : Integrable B)
    (v : ℝ) (e : ∀ n : ℕ, v =
      (∫ z, ((exhaustion f n).normalized R 0).realWeight z * A z) +
      ∫ z, ((exhaustion f n).normalized R 1).realWeight z * B z) :
    v = (1 / 4 : ℝ) * ∫ z, A z := by
  have h₁ := limit_weight f R 0 (1 / 4) A ha (fun x _ => first_eventually f R x)
  have h₂ := limit_weight f R 1 0 B hb (second_eventually f R)
  have h := tendsto_nhds_unique (tendsto_const_nhds.congr'
    (Eventually.of_forall e)) (h₁.add h₂)
  simpa only [zero_mul, add_zero] using h

end WP.AlgebraicGeometry.MarkedCurves.StableReal.OneMarked
