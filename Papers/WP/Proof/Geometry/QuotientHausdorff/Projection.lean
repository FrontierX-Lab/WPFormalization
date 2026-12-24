import Papers.WP.Proof.Geometry.HyperbolicMetric
import Papers.WP.Proof.Geometry.LocalAreaGluing
import Mathlib.MeasureTheory.Measure.Hausdorff

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric MeasureTheory Topology
open scoped UpperHalfPlane MatrixGroups ENNReal
namespace WP.V5.Stage1.QuotientH1
open WP.Geometry.HyperbolicModel

variable (Gamma:Subgroup SL(2,ℝ)) [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]

/-- The actual compatible quotient metric preserves normalized H1 on
EVERY injective Borel piece, by true local-isometry/countable gluing.
No finite area, H1-SFinite or volume fundamental-domain assertion is used. -/
theorem projection_hausdorff_one_image (S:Set ℍ) (hS:MeasurableSet S)
    (hi:Set.InjOn (OrbitSurface.projection Gamma) S):
    (Measure.hausdorffMeasure 1:Measure (OrbitSurface Gamma))
      (OrbitSurface.projection Gamma '' S)=(Measure.hausdorffMeasure 1:Measure ℍ) S:=by
  apply WP.Geometry.HyperbolicArea.measure_image_of_locally_measure_image
    (Measure.hausdorffMeasure 1:Measure ℍ)
    (Measure.hausdorffMeasure 1:Measure (OrbitSurface Gamma))
    (OrbitSurface.projection Gamma) (OrbitSurface.continuous_projection Gamma) ?_ hS hi
  intro x
  obtain ⟨r,hr,hiso⟩:=OrbitSurface.exists_ball_projection_isometry Gamma x
  refine ⟨ball x r,isOpen_ball,mem_ball_self hr,?_⟩
  intro A hA _hm
  let T:Set (ball x r):=Subtype.val ⁻¹' A
  have hs:Subtype.val '' T=A:=by
    ext a
    constructor
    · rintro ⟨q,hq,rfl⟩
      exact hq
    · intro ha
      exact ⟨⟨a,hA ha⟩,ha,rfl⟩
  have hp:(fun q:ball x r=>OrbitSurface.projection Gamma q.val) '' T=
      OrbitSurface.projection Gamma '' A:=by rw [←hs,image_image]
  calc
    _=(Measure.hausdorffMeasure 1:Measure (ball x r)) T:=by
      rw [←hp]
      exact hiso.hausdorffMeasure_image (Or.inl (by norm_num : (0:ℝ)≤1)) T
    _=(Measure.hausdorffMeasure 1:Measure ℍ) A:=by
      have h:=(isometry_subtype_coe:Isometry (Subtype.val:ball x r → ℍ)).hausdorffMeasure_image
        (Or.inl (by norm_num : (0:ℝ)≤1)) T
      rw [hs] at h
      exact h.symm

/-- Restricting to a genuine injective Borel piece gives full measure
preservation, retaining the original quotient Borel and metric. -/
theorem projection_hausdorff_one_measurePreserving_restrict
    (S:Set ℍ) (hS:MeasurableSet S) (hi:Set.InjOn (OrbitSurface.projection Gamma) S):
    MeasurePreserving (OrbitSurface.projection Gamma)
      ((Measure.hausdorffMeasure 1:Measure ℍ).restrict S)
      ((Measure.hausdorffMeasure 1:Measure (OrbitSurface Gamma)).restrict
        (OrbitSurface.projection Gamma '' S)):=by
  refine ⟨OrbitSurface.measurable_projection Gamma,?_⟩
  ext T hT
  rw [Measure.map_apply (OrbitSurface.measurable_projection Gamma) hT,
    Measure.restrict_apply ((OrbitSurface.measurable_projection Gamma) hT),Measure.restrict_apply hT]
  rw [←projection_hausdorff_one_image Gamma
    ((OrbitSurface.projection Gamma ⁻¹' T)∩S)
    (((OrbitSurface.measurable_projection Gamma) hT).inter hS) (hi.mono inter_subset_right)]
  congr 1
  exact Set.image_preimage_inter (OrbitSurface.projection Gamma) S T

end WP.V5.Stage1.QuotientH1
