import Papers.WP.Proof.Local.OriginalLabelRotate

/-! The limiting snake is invariant under independent rotation. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped unitInterval Topology ENNReal
namespace WP.V5.Brownian.BC.SelectedChildJoint
open Common VertexRoot CyclicReroot FiniteForestCoding WP.V5.Brownian.BC.Geometry
open WP.V5.Brownian.TangentCoding WP.V5.Brownian.MeasuredReroot
open OrdinaryOffspring.MarkedSpatialShape

local instance rotSpace : MeasurableSpace C(I, ℝ) := borel _
local instance rotBorel : BorelSpace C(I, ℝ) := ⟨rfl⟩

theorem radialScale_ae_exact :
    ∀ᵐ e ∂normalizedExcursionRadialBridgeLaw.toMeasure,
      radialScale (physicalScale e) = e ∧ e ∈ rootedUnitContourLifetimes := by
  have h : ∀ᵐ e ∂normalizedExcursionRadialBridgeLaw.toMeasure,
      radialScale (physicalScale e) = e := by
    unfold normalizedExcursionRadialBridgeLaw
    rw [ProbabilityMeasure.toMeasure_map]
    exact (ae_map_iff measurable_excursionRadialBridge.aemeasurable
      (measurableSet_eq_fun (continuous_radialScale.comp continuous_physicalScale).measurable
        measurable_id)).mpr (ae_of_all _ radialScale_bridge)
  filter_upwards [h,ae_endpoints_normalizedExcursionRadialBridgeLaw,
    ae_holder_normalizedExcursionRadialBridgeLaw] with e he hEnd hNon
  exact ⟨he,hEnd.1,hEnd.2,hNon.1⟩

theorem pairTurn_snake (r : I) :
    ∀ᵐ p ∂normalizedFiniteSnakeLaw.toMeasure,
      pairTurn (r,snakeScale (unitSnakePair p)) =
        snakeScale (unitSnakePair (recodeUnitFiniteSnake r p)) := by
  have h := radialScale_ae_exact
  rw [← normalizedFiniteSnakeLaw_fst,Measure.fst] at h
  have hh := ae_of_ae_map measurable_fst.aemeasurable h
  filter_upwards [hh,normalizedFiniteSnakeLaw_ae_root_labels] with p hp hz
  apply Prod.ext
  · change heightTurn r (physicalScale p.1) = physicalScale (recodeUnitContourLifetime r p.1)
    rw [heightTurn_eq _ _ (hp.1.symm ▸ hp.2),physicalReroot,hp.1]
  · exact labelTurn_recode r p.2 (hz.2.trans hz.1.symm) labelRatio

theorem scaledSnake_invariant (r : I) :
    scaledSnakeProbability.toMeasure.map (fun p => pairTurn (r,p)) =
      scaledSnakeProbability.toMeasure := by
  have hm : Measurable (fun p => pairTurn (r,p)) :=
    continuous_pairTurn.measurable.comp (measurable_const.prodMk measurable_id)
  unfold scaledSnakeProbability unitSnakePairLaw
  simp only [ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map continuous_snakeScale.measurable continuous_unitSnakePair.measurable,
    Measure.map_map hm (continuous_snakeScale.comp continuous_unitSnakePair).measurable]
  refine (Measure.map_congr (pairTurn_snake r)).trans ?_
  change normalizedFiniteSnakeLaw.toMeasure.map ((snakeScale ∘ unitSnakePair) ∘
    recodeUnitFiniteSnake r) = _
  rw [← Measure.map_map (continuous_snakeScale.comp continuous_unitSnakePair).measurable
    (measurable_recodeUnitFiniteSnake r), normalizedFiniteSnakeLaw_recode_law]

theorem independent_pairTurn (μ : ProbabilityMeasure I) :
    (μ.prod scaledSnakeProbability).map pairTurn = scaledSnakeProbability := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_prod]
  ext A hA
  rw [Measure.map_apply continuous_pairTurn.measurable hA,
    Measure.prod_apply (continuous_pairTurn.measurable hA)]
  have h (r : I) : scaledSnakeProbability.toMeasure (Prod.mk r ⁻¹' (pairTurn ⁻¹' A)) =
      scaledSnakeProbability.toMeasure A := by
    change scaledSnakeProbability.toMeasure ((fun p => pairTurn (r,p)) ⁻¹' A) = _
    have hm : Measurable (fun p => pairTurn (r,p)) :=
      continuous_pairTurn.measurable.comp (measurable_const.prodMk measurable_id)
    rw [← Measure.map_apply hm hA,scaledSnake_invariant]
  simp_rw [h, lintegral_const, measure_univ, mul_one]

end WP.V5.Brownian.BC.SelectedChildJoint
