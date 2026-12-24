import Papers.WP.Proof.Geometry.QuotientHausdorff.Projection
import Papers.WP.Proof.Geometry.HyperbolicFundamentalDomain

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric MeasureTheory Topology
open scoped UpperHalfPlane MatrixGroups ENNReal
namespace WP.V5.Stage1.QuotientH1
open WP.Geometry.HyperbolicModel

variable (Gamma:Subgroup SL(2,ℝ)) [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]

/-- Pointwise, not almost everywhere: the original Borel domain supplies
one genuine representative above EVERY quotient point of T. -/
theorem projection_fundamentalDomain_preimage_image (T:Set (OrbitSurface Gamma)):
    OrbitSurface.projection Gamma ''
      (OrbitSurface.projection Gamma ⁻¹' T∩OrbitSurface.fundamentalDomain Gamma)=T:=by
  ext q
  constructor
  · rintro ⟨z,⟨hz,_⟩,rfl⟩
    exact hz
  · intro hq
    obtain ⟨z,rfl⟩:=OrbitSurface.projection_surjective Gamma q
    obtain ⟨g,hg,_hUnique⟩:=OrbitSurface.fundamentalDomain_existsUnique Gamma z
    refine ⟨g • z,⟨?_,hg⟩,OrbitSurface.projection_smul Gamma g z⟩
    simpa only [mem_preimage,OrbitSurface.projection_smul] using hq

/-- The SAME original fundamentalDomain is an H1 fundamental domain by
its POINTWISE unique-translate theorem. The Poincare-volume-a.e. theorem
is not reused for this different, potentially non-SFinite measure. -/
theorem isFundamentalDomain_hausdorff_one:
    IsFundamentalDomain Gamma (OrbitSurface.fundamentalDomain Gamma)
      (Measure.hausdorffMeasure 1:Measure ℍ):=
  IsFundamentalDomain.mk' (OrbitSurface.measurable_fundamentalDomain Gamma).nullMeasurableSet
    (OrbitSurface.fundamentalDomain_existsUnique Gamma)

/-- Full measure identity for the literal compatible quotient metric and
Borel sigma algebra. No area measure is substituted for normalized H1. -/
theorem quotient_hausdorff_one_eq_map_fundamentalDomain:
    (Measure.hausdorffMeasure 1:Measure (OrbitSurface Gamma))=
      ((Measure.hausdorffMeasure 1:Measure ℍ).restrict (OrbitSurface.fundamentalDomain Gamma)).map
        (OrbitSurface.projection Gamma):=by
  ext T hT
  rw [Measure.map_apply (OrbitSurface.measurable_projection Gamma) hT,
    Measure.restrict_apply ((OrbitSurface.measurable_projection Gamma) hT)]
  rw [←projection_hausdorff_one_image Gamma
    (OrbitSurface.projection Gamma ⁻¹' T∩OrbitSurface.fundamentalDomain Gamma)
    (((OrbitSurface.measurable_projection Gamma) hT).inter (OrbitSurface.measurable_fundamentalDomain Gamma))
    ((OrbitSurface.injOn_fundamentalDomain Gamma).mono inter_subset_right),
    projection_fundamentalDomain_preimage_image]

/-- The actual projection from the H1-restricted original domain is
measure preserving onto the entire actual quotient H1 measure. -/
theorem projection_fundamentalDomain_hausdorff_one_measurePreserving:
    MeasurePreserving (OrbitSurface.projection Gamma)
      ((Measure.hausdorffMeasure 1:Measure ℍ).restrict (OrbitSurface.fundamentalDomain Gamma))
      (Measure.hausdorffMeasure 1:Measure (OrbitSurface Gamma)):=
  ⟨OrbitSurface.measurable_projection Gamma,(quotient_hausdorff_one_eq_map_fundamentalDomain Gamma).symm⟩

end WP.V5.Stage1.QuotientH1
