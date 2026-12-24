import Papers.WP.Proof.Geometry.ConjugateTubeArea
import Papers.WP.Proof.Geometry.HyperbolicCyclicQuotient
import Papers.WP.Proof.Geometry.HyperbolicMeasure

noncomputable section
open scoped UpperHalfPlane MatrixGroups
open Set Metric MeasureTheory
namespace WP.Geometry.HyperbolicModel.OrbitSurface
variable (Γ:Subgroup SL(2,ℝ)) [DiscreteTopology Γ]

/-- Distance to an invariant set descends exactly to the existing quotient
metric, using the already proved attained orbit-distance formula. -/
theorem infDist_projection_image_eq (s:Set ℍ) (hs:s.Nonempty)
    (hinv:∀γ:Γ,∀y∈s,γ • y∈s) (z:ℍ) :
    Metric.infDist (projection Γ z) (projection Γ '' s)=Metric.infDist z s := by
  apply le_antisymm
  · apply (Metric.le_infDist hs).mpr
    intro y hy
    exact (Metric.infDist_le_dist_of_mem (mem_image_of_mem _ hy)).trans
      (dist_projection_le Γ z y)
  · apply (Metric.le_infDist (hs.image (projection Γ))).mpr
    rintro _ ⟨y,hy,rfl⟩
    obtain ⟨γ,hγ⟩ := exists_dist_projection_eq Γ z y
    rw [hγ]
    exact Metric.infDist_le_dist_of_mem (hinv γ y hy)

end WP.Geometry.HyperbolicModel.OrbitSurface
namespace WP.Geometry.HyperbolicModel.Axial.CyclicCoordinates
open Classification
variable (A:SL(2,ℝ)) (hA : 2 < |Matrix.trace A.val|)

theorem hyperbolicAxis_range_invariant (γ:Subgroup.zpowers A) :
    ∀z∈range (hyperbolicAxis A hA),γ • z∈range (hyperbolicAxis A hA) := by
  rintro _ ⟨t,rfl⟩
  obtain ⟨n,hn⟩ := Subgroup.mem_zpowers_iff.mp γ.property
  change (γ:SL(2,ℝ)) • hyperbolicAxis A hA t∈_
  rw [←hn,PrimitiveRoots.zpow_smul_axis A (hyperbolicAxis A hA) (translationLength A)
    (hyperbolicAxis_translates A hA)]
  exact mem_range_self _

variable [DiscreteTopology (Subgroup.zpowers A)]

theorem infDist_cyclic_axis (z:ℍ) :
    Metric.infDist (OrbitSurface.projection (Subgroup.zpowers A) z)
      (OrbitSurface.projection (Subgroup.zpowers A) '' range (hyperbolicAxis A hA))=
      Real.arsinh |(coordinates A hA z).1| := by
  rw [OrbitSurface.infDist_projection_image_eq (Subgroup.zpowers A)
    (range (hyperbolicAxis A hA)) (range_nonempty _)
    (hyperbolicAxis_range_invariant A hA),infDist_hyperbolicAxis]

end WP.Geometry.HyperbolicModel.Axial.CyclicCoordinates
