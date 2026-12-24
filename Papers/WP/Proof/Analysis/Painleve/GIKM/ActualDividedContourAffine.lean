import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Exact Lebesgue changes of coordinates for the straight contour pieces. -/

noncomputable section
set_option autoImplicit false

namespace WP.Analysis.PainleveKapaevSaddleActual

open MeasureTheory Set

private theorem map_volume_affine {b : ℝ} (hb : 0 < b) (c : ℝ) :
    Measure.map (fun s : ℝ => b * s + c) volume = ENNReal.ofReal b⁻¹ • volume := by
  have hMul : Measurable (fun s : ℝ => b * s) := by fun_prop
  have hAdd : Measurable (fun s : ℝ => s + c) := by fun_prop
  change Measure.map ((fun s : ℝ => s + c) ∘ (fun s : ℝ => b * s)) volume = _
  rw [← Measure.map_map hAdd hMul, Real.map_volume_mul_left hb.ne', abs_of_pos (inv_pos.mpr hb),
    Measure.map_smul, map_add_right_eq_self]
  exact hAdd.aemeasurable

theorem map_volume_restrict_affine {b : ℝ} (hb : 0 < b) (c : ℝ) {T : Set ℝ}
    (hT : MeasurableSet T) :
    Measure.map (fun s : ℝ => b * s + c) (volume.restrict ((fun s => b * s + c) ⁻¹' T)) =
      ENNReal.ofReal b⁻¹ • volume.restrict T := by
  rw [← Measure.restrict_map (by fun_prop) hT, map_volume_affine hb, Measure.restrict_smul]

theorem memLp_comp_restricted_affine {b : ℝ} (hb : 0 < b) (c : ℝ) {T : Set ℝ}
    (hT : MeasurableSet T) {f : ℝ → ℂ} {p : ENNReal} (hf : MemLp f p (volume.restrict T)) :
    MemLp (fun s => f (b * s + c)) p (volume.restrict ((fun s => b * s + c) ⁻¹' T)) := by
  have hh := hf.smul_measure (c := ENNReal.ofReal b⁻¹) ENNReal.ofReal_ne_top
  rw [← map_volume_restrict_affine hb c hT] at hh
  exact hh.comp_of_map (by fun_prop)

theorem integral_comp_restricted_affine {b : ℝ} (hb : 0 < b) (c : ℝ) {T : Set ℝ}
    (hT : MeasurableSet T) {f : ℝ → ℂ} (hf : AEStronglyMeasurable f (volume.restrict T)) :
    (∫ s in (fun s => b * s + c) ⁻¹' T, f (b * s + c)) =
      b⁻¹ • ∫ t in T, f t := by
  have hh : AEStronglyMeasurable f
      (Measure.map (fun s : ℝ => b * s + c) (volume.restrict ((fun s => b * s + c) ⁻¹' T))) := by
    rw [map_volume_restrict_affine hb c hT]
    exact hf.smul_measure _
  rw [← integral_map (by fun_prop) hh, map_volume_restrict_affine hb c hT, integral_smul_measure,
    ENNReal.toReal_ofReal (inv_nonneg.mpr hb.le)]

end WP.Analysis.PainleveKapaevSaddleActual
