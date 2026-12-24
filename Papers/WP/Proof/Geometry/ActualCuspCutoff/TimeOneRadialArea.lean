import Papers.WP.Proof.Geometry.PoincareBallArea
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! The area variable for the time-one hyperbolic heat integral. -/

noncomputable section
set_option autoImplicit false

open Real MeasureTheory Set Metric
open scoped ENNReal UpperHalfPlane MatrixGroups

namespace WP.V5.Spectral.PlanarCutoffs.TimeOne

theorem area_coordinate (p : ℍ) :
    Measure.map (fun q : ℍ => Real.cosh (dist q p)) volume =
      ENNReal.ofReal (2 * π) • (volume.restrict (Ici (1 : ℝ))) := by
  let m := Measure.map (fun q : ℍ => Real.cosh (dist q p)) volume
  have hm (r : ℝ) : m (Iio r) = ENNReal.ofReal (2 * π * (r - 1)) := by
    rw [show m = _ from rfl, Measure.map_apply (by fun_prop) measurableSet_Iio]
    by_cases hr : 1 ≤ r
    · have hp : (fun q : ℍ => Real.cosh (dist q p)) ⁻¹' Iio r = ball p (Real.arcosh r) := by
        ext q
        change Real.cosh (dist q p) < r ↔ dist q p < Real.arcosh r
        simpa only [Real.cosh_arcosh hr, abs_of_nonneg dist_nonneg,
          abs_of_nonneg (Real.arcosh_nonneg hr)] using
          (Real.cosh_lt_cosh (x := dist q p) (y := Real.arcosh r))
      rw [hp, WP.Geometry.HyperbolicArea.volume_ball p _ (Real.arcosh_nonneg hr),
        Real.cosh_arcosh hr]
    · have hp : (fun q : ℍ => Real.cosh (dist q p)) ⁻¹' Iio r = ∅ := by
        ext q
        exact iff_of_false (not_lt.mpr ((le_of_not_ge hr).trans (Real.one_le_cosh _)))
          (notMem_empty q)
      rw [hp, measure_empty, ENNReal.ofReal_of_nonpos
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr (le_of_not_ge hr)))]
  refine Measure.ext_of_generateFrom_of_iUnion (range Iio) (fun n : ℕ => Iio (n : ℝ))
    (borel_eq_generateFrom_Iio ℝ) isPiSystem_Iio ?_ (fun n => ⟨_,rfl⟩) ?_ ?_
  · ext x
    exact iff_of_true (mem_iUnion.mpr (exists_nat_gt x)) (mem_univ _)
  · intro n
    exact (hm n).trans_ne ENNReal.ofReal_ne_top
  · rintro s ⟨r,rfl⟩
    rw [hm, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply measurableSet_Iio,
      Iio_inter_Ici, Real.volume_Ico, ENNReal.ofReal_mul (by positivity)]

theorem power_tail (n : ℕ) (hn : 2 ≤ n) :
    IntegrableOn (fun x : ℝ => (x ^ n)⁻¹) (Ici 1) volume := by
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  have h : -(n : ℝ) < -1 := neg_lt_neg (by exact_mod_cast (show 1 < n from hn))
  refine (integrableOn_Ioi_rpow_of_lt h zero_lt_one).congr_fun ?_ measurableSet_Ioi
  intro t ht
  change 1 < t at ht
  change t ^ (-(n : ℝ)) = (t ^ n)⁻¹
  rw [Real.rpow_neg (by linarith : 0 ≤ t), Real.rpow_natCast]

theorem area_power_tail (p : ℍ) (n : ℕ) (hn : 2 ≤ n) :
    Integrable (fun q : ℍ => (Real.cosh (dist q p) ^ n)⁻¹) volume := by
  let g := fun x : ℝ => (x ^ n)⁻¹
  have hm : Measurable g := by unfold g; fun_prop
  refine (integrable_map_measure (g := g) hm.aestronglyMeasurable
    (f := fun q : ℍ => Real.cosh (dist q p)) (by fun_prop)).mp ?_
  rw [area_coordinate]
  exact (power_tail n hn).smul_measure ENNReal.ofReal_ne_top

end WP.V5.Spectral.PlanarCutoffs.TimeOne
