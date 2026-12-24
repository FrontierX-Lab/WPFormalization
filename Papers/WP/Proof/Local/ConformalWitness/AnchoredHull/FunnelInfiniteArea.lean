import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.FunnelWallModel

/-! An entire open exterior funnel has infinite original area. Its own
primitive period gives a single embedded unbounded half-strip. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000

open Set Metric MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Local.ConformalWitness.AnchoredHull

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification
open WP.Geometry.HyperbolicModel.Axial.CyclicCoordinates
open WP.V5.Stage1.CylinderCalibration WP.V5.Stage1.CylinderCompact WP.V5.Stage1.CyclicMetric

/-- The original Poincare area of either complete open funnel of a cyclic
quotient is infinite. -/
theorem actual_cyclic_funnel_area_eq_top
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (g : SL(2, ℝ)) (hg : 2 < |Matrix.trace g.val|) (hΓ : Γ = Subgroup.zpowers g)
    (sign : ℝ) (hs : sign ≠ 0) :
    OrbitSurface.area Γ (actualCyclicFunnel Γ g hg hΓ sign) = ⊤ := by
  subst Γ
  let H := Subgroup.zpowers g
  let π := OrbitSurface.projection H
  let L := translationLength g
  let A := {u : ℝ | 0 < sign * u}
  let T := (coordinates g hg).symm '' (A ×ˢ Ico 0 L)
  have hA : IsOpen A := isOpen_lt continuous_const (continuous_const.mul continuous_id)
  have hT : MeasurableSet T := (coordinates g hg).symm.measurableEmbedding.measurableSet_image.mpr
    (hA.measurableSet.prod measurableSet_Ico)
  have hAvol : volume A = ⊤ := by
    rcases lt_or_gt_of_ne hs with hn | hp
    · have hEq : A = Iio 0 := by
        ext z
        change 0 < sign * z ↔ z < 0
        constructor
        · intro h
          exact ((mul_pos_iff.mp h).resolve_left fun hPos => hn.not_gt hPos.1).2
        · exact mul_pos_of_neg_of_neg hn
      rw [hEq, Real.volume_Iio]
    · have hEq : A = Ioi 0 := by
        ext z
        change 0 < sign * z ↔ 0 < z
        exact mul_pos_iff_of_pos_left hp
      rw [hEq, Real.volume_Ioi]
  have hTvol : volume T = ⊤ := by
    change volume ((coordinates g hg).symm '' (A ×ˢ Ico 0 L)) = _
    rw [volume_image_coordinates_symm g hg (hA.measurableSet.prod measurableSet_Ico)]
    change (volume.prod volume) (A ×ˢ Ico 0 L) = _
    rw [Measure.prod_prod, hAvol, Real.volume_Ico, sub_zero,
      ENNReal.top_mul (ENNReal.ofReal_ne_zero_iff.mpr (translationLength_pos g hg))]
  have hTLen (z : ℍ) (hz : z ∈ T) : (coordinates g hg z).2 ∈ Ico 0 L := by
    obtain ⟨x, hx, rfl⟩ := hz
    rw [(coordinates g hg).apply_symm_apply]
    exact hx.2
  have hInj : InjOn π T := by
    intro u hu v hv he
    let e := range (hyperbolicAxis g hg)
    let w := max (infDist u e) (infDist v e) + 1
    apply projection_injOn_tubePeriodStrip g hg w
    · exact (mem_tubePeriodStrip g hg u w).mpr
        ⟨(le_max_left _ _).trans_lt (lt_add_of_pos_right _ zero_lt_one), hTLen u hu⟩
    · exact (mem_tubePeriodStrip g hg v w).mpr
        ⟨(le_max_right _ _).trans_lt (lt_add_of_pos_right _ zero_lt_one), hTLen v hv⟩
    · exact he
  have hSub : π '' T ⊆ actualCyclicFunnel H g hg rfl sign := by
    rintro _ ⟨z, ⟨q, hq, rfl⟩, rfl⟩
    change 0 < sign * actualCyclicRadius H g hg rfl
      (OrbitSurface.projection H ((coordinates g hg).symm q))
    rw [actualCyclicRadius_projection]
    have he :
        waistRadius (normalizedPoint g hg ((coordinates g hg).symm q)) = Real.arsinh q.1 := by
      change Real.arsinh (coordinates g hg ((coordinates g hg).symm q)).1 = _
      rw [(coordinates g hg).apply_symm_apply]
    rw [he]
    have hQ : 0 < sign * q.1 := hq.1
    rcases mul_pos_iff.mp hQ with ⟨hs, hq⟩ | ⟨hs, hq⟩
    · exact mul_pos hs (Real.arsinh_pos_iff.mpr hq)
    · exact mul_pos_of_neg_of_neg hs (Real.arsinh_neg_iff.mpr hq)
  apply top_le_iff.mp
  have h := measure_mono (μ := OrbitSurface.area H) hSub
  rw [OrbitSurface.area_image H hT hInj, hTvol] at h
  exact h

/-- Every actual exterior funnel of the compact-boundary closed convex
core has infinite area in the original quotient. -/
theorem actual_core_exterior_component_area_eq_top
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (C : Set ℍ) (hInv : Invariant Γ C) (hc : IsClosed C)
    (hconv : GeodesicallyConvex C) (hgeo : LocallyGeodesicBoundary C)
    (hB : IsCompact (boundary Γ C)) (o : ℍ) (ho : o ∈ interior C)
    (x : ℍ) (hx : x ∉ C) :
    OrbitSurface.area Γ
      (connectedComponentIn (imageDomain Γ C)ᶜ (OrbitSurface.projection Γ x)) = ⊤ := by
  let : LocallyPathConnectedSpace ℍ := planeCoordinates.symm.locallyPathConnectedSpace
  let : LocallyPathConnectedSpace (OrbitSurface Γ) :=
    (OrbitSurface.isOpenQuotientMap_projection Γ).isQuotientMap.locallyPathConnectedSpace
  let F := connectedComponentIn (imageDomain Γ C)ᶜ (OrbitSurface.projection Γ x)
  let H := componentGroup Γ F x
  let : DiscreteTopology H := SubgroupLoops.discrete_of_le _ Γ (componentGroup_le Γ F x)
  let : IsCancelSMul H ℍ := SubgroupLoops.free_of_le _ Γ (componentGroup_le Γ F x)
  have hπ : OrbitSurface.projection Γ x ∉ imageDomain Γ C := by
    intro h
    apply hx
    rw [← preimage_imageDomain Γ C hInv]
    exact h
  have hxF : OrbitSurface.projection Γ x ∈ F := mem_connectedComponentIn hπ
  have hF : IsOpen F := (imageDomain_closed Γ C hInv hc).isOpen_compl.connectedComponentIn
  let : PathConnectedSpace F := isPathConnected_iff_pathConnectedSpace.mp
    (hF.isConnected_iff_isPathConnected.mp ⟨⟨_, hxF⟩, isPreconnected_connectedComponentIn⟩)
  obtain ⟨g, hg, hH, sign, hSign, hEq⟩ := actual_core_funnel_model Γ C hInv hc hconv hgeo hB o ho x hx
  let E := actualCyclicFunnel H g hg hH sign
  have hArea : OrbitSurface.area H E = ⊤ :=
    actual_cyclic_funnel_area_eq_top H g hg hH sign hSign
  let f := SubgroupLoops.inclusion H Γ (componentGroup_le Γ F x)
  have hImg : f '' E = F := by
    change f '' actualCyclicFunnel H g hg hH sign = F
    rw [hEq]
    exact inclusion_image_component_eq_region Γ F x hxF
  change OrbitSurface.area Γ F = ⊤
  rw [← hImg, inclusion_component_area_image Γ F x E
    (actualCyclicFunnel_isOpen H g hg hH sign).measurableSet hEq.subset]
  exact hArea

end WP.V5.Local.ConformalWitness.AnchoredHull
