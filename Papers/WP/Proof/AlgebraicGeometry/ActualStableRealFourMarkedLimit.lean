import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealFourMarkedExhaustion
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealFourMarkedDensity

/-! The normalized first integral and the two negligible orbits. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.FourMarked

open ComplexEtale Pieces MeasureTheory
variable {i j : Index copies} {x y : Model 1}


local notation "ι₀" => label 0
variable (R : system.Pairs)

theorem limit_weight (k : Fin 3) (c : ℝ) (G : RealModel 1 → ℝ) (hG : Integrable G)
    (hc : ∀ x : Model 1, x ≠ 0 → x ∈ locus →
      ∀ᶠ n in atTop, ((cover n).normalized R k).weight x = c) :
    Tendsto (fun n => ∫ z, ((cover n).normalized R k).realWeight z * G z) atTop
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
    change ‖((cover n).normalized R k).weight (complexify 1 z)‖ ≤ 1
    rw [Real.norm_of_nonneg (((cover n).normalized R k).nonneg _)]
    exact normalized_weight_le R _ _ _
  · have han : ∀ᵐ z : RealModel 1, z ≠ 0 := by
      rw [ae_iff]
      simp
    have hb : ∀ᵐ z : RealModel 1, z ≠ (complexify 1).symm 1 := by
      rw [ae_iff]
      simp
    filter_upwards [han,hb] with z hz h'
    have he : complexify 1 z ≠ 0 := (map_ne_zero_iff _ (complexify 1).injective).mpr hz
    have hy : complexify 1 z ∈ locus :=
      in_chart.mpr fun e => h' ((complexify 1).eq_symm_apply.mpr e)
    apply tendsto_const_nhds.congr'
    filter_upwards [hc _ he hy] with n hn
    exact congrArg (· * G z) hn.symm


def integral (k : Fin 3) (n : ℕ) : ℝ :=
  ∫ z, ((cover n).normalized R k).realWeight z *
    (connection R).curvature.val (label k) z (Pi.basisFun ℝ (Fin 2))

theorem main_limit : Tendsto (integral R 0) atTop (𝓝 1) := by
  have h := limit_weight R 0 1 density density_integrable
    (fun _ hn hx => main_eventually R hx hn)
  rw [density_integral,one_mul] at h
  apply h.congr
  intro n
  apply integral_congr_ae
  filter_upwards with z
  by_cases he : ((cover n).normalized R 0).realWeight z = 0
  · rw [he,zero_mul,zero_mul]
  let u := (cover n).normalized R 0
  have hz : complexify 1 z ∈ locus := u.inside (u.supported _ he)
  rw [connection_density R _ hz]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.FourMarked
