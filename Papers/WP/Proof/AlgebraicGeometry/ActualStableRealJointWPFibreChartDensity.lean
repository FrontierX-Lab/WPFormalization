import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFibreChartMass

/-! Identification of the measured area on ordinary disks and removal of the countable cusp set. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Filter Function _root_.Topology MeasureTheory
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped UpperHalfPlane MatrixGroups Topology Manifold ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale ComplexEtale.Forget ComplexEtale.Forget.Fibre
open Physical.Liouville
open Physical.Holonomy.Goldman.Periods.Filling
open WP.Geometry.Prestable WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.V5.Local WP.V5.Local.Representation
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Local.ConformalWitness.FilledComplex

namespace Surface

variable {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
local notation "π" => OrbitSurface.projection Γ
local notation "O" => oldPoint Γ
local notation "μ" => OrbitSurface.area Γ
local notation "U" => OpenPartialHomeomorph (FilledPoint Γ) ℂ

variable (e : OpenPartialHomeomorph (FilledPoint Γ) ℂ)


def chartDensity (z : ℂ) := ENNReal.ofReal (2 * Real.exp (areaLog e.symm z))

theorem chartMass_supported : (chartMass e).restrict (chartOrdinary e) = chartMass e := by
  have hm := (projected_continuous e).aemeasurable
    («μ» := μ) (projected_open e).measurableSet
  apply Measure.restrict_eq_self_of_ae_mem
  apply (ae_map_iff hm (chartOrdinary_open e).measurableSet).mpr
  filter_upwards [ae_restrict_mem («μ» := μ) (projected_open e).measurableSet] with p hp
  change projectedChart e p ∈ chartOrdinary e
  rw [chartOrdinary_eq]
  exact mem_image_of_mem _ hp

theorem chartMass_local (he : ∀ z ∈ e.target, Immerses Γ e.symm z)
    (z : chartOrdinary e) :
    ∃ t : Set ℂ, z.val ∈ t ∧ IsOpen t ∧
      (chartMass e).restrict t = (volume.withDensity (chartDensity e)).restrict t := by
  obtain ⟨a,ha⟩ := regular_area (he z.val z.property.1) z.property.2
  obtain ⟨t,ht,ho,hz⟩ := mem_nhds_iff.mp (ha.and (e.open_target.mem_nhds z.property.1))
  refine ⟨t,hz,ho,(Measure.restrict_congr_meas ho.measurableSet).mpr ?_⟩
  intro s hst hs
  have hT : s ⊆ e.target := fun _ h => (ht (hst h)).2
  rw [chartMass_apply e hs hT, withDensity_apply _ hs]
  exact local_pullback_area (a := a) hs (e.symm.injOn.mono hT)
    (fun w hw => ⟨(ht (hst hw)).1.2.2.1,(ht (hst hw)).1.2.2.2.2⟩)

theorem chartMass_density (he : ∀ z ∈ e.target, Immerses Γ e.symm z) :
    chartMass e = (volume.restrict e.target).withDensity (chartDensity e) := by
  choose t ht ho hm using chartMass_local e he
  obtain ⟨s,hc,hU⟩ := TopologicalSpace.isOpen_iUnion_countable t ho
  have hS : chartOrdinary e ⊆ ⋃ z ∈ s, t z := by
    rw [hU]
    exact fun z hz => mem_iUnion.mpr ⟨⟨z,hz⟩,ht ⟨z,hz⟩⟩
  have h := Measure.restrict_congr_mono hS
    ((Measure.restrict_biUnion_congr hc).mpr (fun i _ => hm i))
  rw [chartMass_supported, restrict_withDensity (chartOrdinary_open e).measurableSet,
    Measure.restrict_congr_set (chartOrdinary_ae e)] at h
  exact h

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
