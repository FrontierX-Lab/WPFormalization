import Papers.WP.Proof.Local.MarkedSumSites

/-! Recover the exact distribution of linear projections on a marked word. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped ENNReal

namespace WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
open Common VertexRoot CyclicReroot WP.V5.Brownian.BC.Geometry OrdinarySpatialCylinder

variable {J : Type} [Fintype J]

theorem measurable_linear_proj (b : J → ℝ) (p : J → List ℕ) :
    Measurable (pathLinearCombination b p) :=
  Finset.measurable_sum _ fun j _ =>
    measurable_const.mul (measurable_ordinarySpatialRankLabel (p j))

theorem site_projection_law (s : MarkedSpatialShape)
    (hs : originalOrdinaryMarkedWordLaw {s.code} ≠ 0)
    (N : ℕ) (hn : 0 < N) (b : J → ℝ) (p : J → List ℕ) :
    let μ := ChildLaw.conditionedChild N
    let A := {t | ordinaryMarkedWordReadout t = s.code}
    (μ.restrict A).map (pathLinearCombination b p) =
      μ A • SpatialSum.law (s.siteMeasures b p) := by
  intro μ A
  have : IsProbabilityMeasure μ := ChildLaw.conditionedChild_probability _ hn
  have := SpatialSum.law_prob (s.site_prob hs b p)
  have := (SpatialSum.law (s.siteMeasures b p)).smul_finite (measure_ne_top μ A)
  apply Measure.ext_of_charFun
  funext r
  rw [charFun_apply_real,integral_map (measurable_linear_proj b p).aemeasurable (by fun_prop)]
  conv_rhs =>
    rw [charFun_apply_real,integral_smul_measure,← charFun_apply_real,
      s.site_characteristic hs]
  refine Eq.trans ?_ (s.characteristic_integral N (fun j => r * b j) p)
  apply integral_congr_ae
  filter_upwards with t
  simp only [pathLinearCombination,mul_assoc,← Finset.mul_sum,Complex.ofReal_mul]
  ring_nf

end WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
