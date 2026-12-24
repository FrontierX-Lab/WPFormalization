import Papers.WP.Proof.Local.MarkedSumLaw

/-! Polynomial tail bound in a single marked word with the exact leaf mass. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped ENNReal

namespace WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
open Common VertexRoot CyclicReroot WP.V5.Brownian.BC.Geometry OrdinarySpatialCylinder

variable {J : Type} [Fintype J]

theorem site_projection_bound (s : MarkedSpatialShape)
    (hs : originalOrdinaryMarkedWordLaw {s.code} ≠ 0)
    (N : ℕ) (hn : 0 < N) (b : J → ℝ) (p : J → List ℕ) (n : ℕ)
    (he : Even (n + 2)) (v : ℝ) (hv : 0 < v)
    (h : ∀ μ ∈ s.siteMeasures b p, SpatialSum.Controlled n μ)
    {C : ℝ} (hC : ((s.siteMeasures b p).map (SpatialSum.cost n)).sum ≤ C) :
    let μ := ChildLaw.conditionedChild N
    let A := {t | ordinaryMarkedWordReadout t = s.code}
    μ ({t | v ≤ |pathLinearCombination b p t|} ∩ A) ≤ μ A *
      (ENNReal.ofReal (Real.exp (2 ^ (n+2) * C)) / ENNReal.ofReal (v ^ (n+2))) := by
  intro μ A
  let ν := SpatialSum.law (s.siteMeasures b p)
  let E := {y : ℝ | v ≤ |y|}
  have hE : MeasurableSet E := measurableSet_le measurable_const measurable_id.abs
  have eq : μ ({t | v ≤ |pathLinearCombination b p t|} ∩ A) = μ A * ν E := by
    have hm := congrArg (fun m : Measure ℝ => m E) (s.site_projection_law hs N hn b p)
    rw [Measure.map_apply (measurable_linear_proj _ _) hE,
      Measure.restrict_apply ((measurable_linear_proj _ _) hE),Measure.smul_apply] at hm
    exact hm
  rw [eq]
  apply mul_le_mul_right
  have hp : Measurable (SpatialSum.potential n) := by unfold SpatialSum.potential; fun_prop
  have hsub : E ⊆ {z | ENNReal.ofReal (v ^ (n+2)) ≤ SpatialSum.potential n z} := by
    intro y hy
    exact ENNReal.ofReal_le_ofReal ((pow_le_pow_left₀ hv.le (show v ≤ |y| from hy) _).trans
      (le_add_of_nonneg_left zero_le_one))
  refine (measure_mono hsub).trans ((meas_ge_le_lintegral_div hp.aemeasurable
    (ENNReal.ofReal_pos.mpr (by positivity)).ne' ENNReal.ofReal_ne_top).trans ?_)
  exact ENNReal.div_le_div_right ((SpatialSum.law_potential he h).trans
    (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left hC (by positivity))))) _

end WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
