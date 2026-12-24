import Papers.WP.Proof.Geometry.ActualNativeCollarCover.ActualBoundaryMetricTube

/-! The literal trimmed interior lies STRICTLY beyond the physical trimming
radius in every original collar chart. The equality seam is excluded by actual
closure of the removed open tube, rather than an extra trace condition. -/

noncomputable section

open Set Metric
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.FermiCollar

open ClassicalTargets WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain FiniteCut
open WP.Geometry.HyperbolicCollar

theorem actual_trimmed_interior_radial_gt (Gamma : Subgroup SL(2, ℝ))
    [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]
    (F : Finset (Classes.Primitive Gamma)) (z : ℍ)
    (c : Classes.Primitive Gamma) (hc : c ∈ F) (delta : Gamma)
    (b : ℝ) (hb : Classes.length Gamma c < b) (p : Plane)
    (hp : (actualCutLiftFermiChart Gamma c delta).symm p ∈
      interior (actualTrimmedPieceDomain Gamma F z b)) :
    physicalTrimmingRadius (Classes.length Gamma c) b < |p.1| := by
  let R := physicalTrimmingRadius (Classes.length Gamma c) b
  let e := actualCutLiftFermiChart Gamma c delta
  have hR : 0 < R := physicalTrimmingRadius_pos _ b (Classes.length_pos Gamma c) hb
  let S := OrbitSurface.projection Gamma ⁻¹' actualRemovedCollars Gamma F b
  have hno : e.symm p ∉ closure S := by
    have hsub : actualTrimmedPieceDomain Gamma F z b ⊆ Sᶜ := inter_subset_right
    have h := interior_mono hsub hp
    rwa [interior_compl] at h
  have hinner : e.symm '' (Ioo (-R) R ×ˢ (univ : Set ℝ)) ⊆ S := by
    rintro _ ⟨q, hq, rfl⟩
    have hrad : |q.1| < R := abs_lt.mpr hq.1
    have haxis : (axisLift Gamma c delta).Nonempty :=
      ⟨(delta : SL(2, ℝ)) • (Classes.representative Gamma c).axis 0,
        ⟨_, mem_range_self 0, rfl⟩⟩
    have htube : OrbitSurface.projection Gamma (e.symm q) ∈
        OrbitSurface.projection Gamma '' {x | infDist x (axisLift Gamma c delta) < R} := by
      refine ⟨e.symm q, ?_, rfl⟩
      change infDist (e.symm q) (axisLift Gamma c delta) < R
      rw [actual_lift_distance_Fermi, e.apply_symm_apply]
      exact hrad
    rw [projection_image_metric_tube Gamma _ haxis R] at htube
    have hm : OrbitSurface.projection Gamma (e.symm q) ∈
        actualPrimitiveTrimmingCollar Gamma c b := by
      change infDist (OrbitSurface.projection Gamma (e.symm q)) (Classes.trace Gamma c) < R
      change infDist (OrbitSurface.projection Gamma (e.symm q))
        (OrbitSurface.projection Gamma '' axisLift Gamma c delta) < R at htube
      rwa [projection_axisLift] at htube
    exact mem_iUnion.mpr ⟨c, mem_iUnion.mpr ⟨hc, hm⟩⟩
  by_contra hn
  have hrad : |p.1| ≤ R := le_of_not_gt hn
  have hpcl : p ∈ closure (Ioo (-R) R ×ˢ (univ : Set ℝ)) := by
    rw [closure_prod_eq, closure_Ioo (by linarith : -R ≠ R), closure_univ]
    exact ⟨abs_le.mp hrad, mem_univ _⟩
  apply hno
  apply closure_mono hinner
  exact mem_closure_image e.symm.continuous.continuousAt hpcl

end WP.V5.Stage1.FermiCollar
