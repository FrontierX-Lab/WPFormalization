import Papers.WP.Proof.Local.MarkedSpatialCylinder
import Papers.WP.Proof.RandomGeometry.V5BCNative.ConditionedChild.SizeConditioning

/-! Conditioning on the literal leaf count preserves the joint product
formula on every marked shape, including words with zero probability. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open MeasureTheory Set
open scoped ENNReal
namespace WP.V5.Brownian.BC.OrdinaryOffspring
open Common VertexRoot CyclicReroot WP.V5.Brownian.BC.Geometry

theorem MarkedSpatialShape.leaf_slice (s : MarkedSpatialShape) (m : ℕ) :
    ∃ c : ℝ≥0∞, (ChildLaw.conditionedChild m).restrict
      {t | ordinaryMarkedWordReadout t = s.code} = c • markedTreeMass s := by
  let A := {t | ordinaryMarkedWordReadout t = s.code}
  let B := {t : FiniteTree | t.1.numLeaves = m}
  have hA : MeasurableSet A := measurable_ordinaryMarkedWordReadout (measurableSet_singleton _)
  rw [ChildLaw.conditionedChild,Measure.restrict_smul,Measure.restrict_restrict hA]
  by_cases hs : (s.code.map Prod.snd).sum = m
  · have he : A ∩ B =ᵐ[ordinaryChildLaw] A := by
      filter_upwards [SourceConstruction.criticalTreeMeasure_ae_strict (Real.pi / 2),
        criticalOrdinaryHalf_ae_noRightCubicAngles] with t ht hr
      apply propext
      refine ⟨fun h => h.1,fun h => ⟨h,?_⟩⟩
      change t.1.numLeaves = m
      rw [← ordinaryMarkedWordReadout_red_sum ⟨⟨t,ht⟩,hr⟩,show ordinaryMarkedWordReadout t =
        s.code from h,hs]
    exact ⟨_,congrArg (fun μ => (ordinaryLeafMass m)⁻¹ • μ) (Measure.restrict_congr_set he)⟩
  · have he : A ∩ B =ᵐ[ordinaryChildLaw] ∅ := by
      filter_upwards [SourceConstruction.criticalTreeMeasure_ae_strict (Real.pi / 2),
        criticalOrdinaryHalf_ae_noRightCubicAngles] with t ht hr
      apply propext
      refine iff_false_intro (fun h => hs ?_)
      rw [← show ordinaryMarkedWordReadout t = s.code from h.1,
        ordinaryMarkedWordReadout_red_sum ⟨⟨t,ht⟩,hr⟩]
      exact h.2
    exact ⟨0,by rw [Measure.restrict_congr_set he,Measure.restrict_empty,smul_zero,zero_smul]⟩

theorem MarkedSpatialShape.leaf_integral (s : MarkedSpatialShape) (m : ℕ)
    (f : LocalDisplacementTest) (hf : ∀ a v, Measurable (f a v)) (a : List ℕ) :
    (∫ t in {t | ordinaryMarkedWordReadout t = s.code}, s.test f a t
        ∂ChildLaw.conditionedChild m) =
      (ChildLaw.conditionedChild m).real {t | ordinaryMarkedWordReadout t = s.code} •
        s.mean f a := by
  obtain ⟨c,hc⟩ := s.leaf_slice m
  rw [measureReal_def,← Measure.restrict_apply_univ,hc,integral_smul_measure,
    MarkedSpatialShape.test_integral f hf,Measure.smul_apply,smul_eq_mul,markedTreeMass_univ,
    ENNReal.toReal_mul,mul_smul]

end WP.V5.Brownian.BC.OrdinaryOffspring
