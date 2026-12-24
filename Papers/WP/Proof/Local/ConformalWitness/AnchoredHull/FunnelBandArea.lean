import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.FunnelWallModel
import Papers.WP.Proof.Local.FunnelMover.WallDistance
import Papers.WP.Proof.Geometry.CyclicTransverseSliceArea
import Papers.WP.Proof.Geometry.QuotientTubeDistance

/-! Exact finite area of the band in each actual exterior funnel of a
closed convex, compact-boundary core. The width is distance to the core. -/

noncomputable section
set_option autoImplicit false
open Set Metric MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Local.ConformalWitness.AnchoredHull

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification
open WP.Geometry.HyperbolicModel.Axial.CyclicCoordinates
open WP.V5.Stage1.CylinderCalibration WP.V5.Stage1.CylinderCompact WP.V5.Stage1.CyclicMetric
open WP.V5.Local.FunnelConfinement WP.V5.Local.FunnelMover

private theorem abs_arsinh_eq (a : ℝ) : |Real.arsinh a| = Real.arsinh |a| := by
  rcases le_or_gt 0 a with h | h
  · rw [abs_of_nonneg (Real.arsinh_nonneg_iff.mpr h), abs_of_nonneg h]
  · rw [abs_of_neg (Real.arsinh_neg_iff.mpr h), abs_of_neg h, Real.arsinh_neg]

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- The actual cyclic quotient of a funnel has exactly the one-sided area
at every radius. Its outer boundary is retained. -/
theorem actual_cyclic_funnel_band_area
    (g : SL(2, ℝ)) (hg : 2 < |Matrix.trace g.val|) (hΓ : Γ = Subgroup.zpowers g)
    (sign : ℝ) (hs : sign ≠ 0) (r : ℝ) :
    OrbitSurface.area Γ (actualCyclicFunnel Γ g hg hΓ sign ∩
      {q | |actualCyclicRadius Γ g hg hΓ q| ≤ r}) =
      ENNReal.ofReal (translationLength g * Real.sinh r) := by
  subst Γ
  let H := Subgroup.zpowers g
  let π := OrbitSurface.projection H
  let B := actualCyclicFunnel H g hg rfl sign ∩
    {q | |actualCyclicRadius H g hg rfl q| ≤ r}
  have hB (z : ℍ) : π z ∈ B ↔
      0 < sign * Real.arsinh (coordinates g hg z).1 ∧
      |(coordinates g hg z).1| ≤ Real.sinh r := by
    change (0 < sign * Real.arsinh (coordinates g hg z).1 ∧
      |Real.arsinh (coordinates g hg z).1| ≤ r) ↔ _
    rw [abs_arsinh_eq, ← Real.sinh_le_sinh (x := Real.arsinh _), Real.sinh_arsinh]
  change OrbitSurface.area H B = _
  rcases lt_or_gt_of_ne hs with hn | hp
  · have hcase (z : ℍ) : π z ∈ B ↔
        -Real.sinh r ≤ (coordinates g hg z).1 ∧ (coordinates g hg z).1 < 0 := by
      have hn' (t : ℝ) : 0 < sign * t ↔ t < 0 := by
        constructor
        · intro ht
          exact ((mul_pos_iff.mp ht).resolve_left fun h => hn.not_gt h.1).2
        · exact mul_pos_of_neg_of_neg hn
      rw [hB, hn', Real.arsinh_neg_iff]
      constructor
      · rintro ⟨hNeg, hBound⟩
        rw [abs_of_neg hNeg] at hBound
        exact ⟨neg_le.mp hBound, hNeg⟩
      · rintro ⟨hBound, hNeg⟩
        exact ⟨hNeg, by rw [abs_of_neg hNeg]; exact neg_le.mpr hBound⟩
    have he : B = π '' {z | -Real.sinh r ≤ (coordinates g hg z).1 ∧
        (coordinates g hg z).1 < 0} := by
      ext q
      constructor
      · intro hq
        obtain ⟨z, rfl⟩ := OrbitSurface.projection_surjective H q
        exact ⟨z, (hcase z).mp hq, rfl⟩
      · rintro ⟨z, hz, rfl⟩
        exact (hcase z).mpr hz
    rw [he]
    exact area_cyclic_negative_half_band g hg r
  · have hcase (z : ℍ) : π z ∈ B ↔
        0 < (coordinates g hg z).1 ∧ (coordinates g hg z).1 ≤ Real.sinh r := by
      rw [hB, mul_pos_iff_of_pos_left hp, Real.arsinh_pos_iff]
      constructor <;> rintro ⟨hPos, hBound⟩ <;> exact
        ⟨hPos, by simpa only [abs_of_pos hPos] using hBound⟩
    have he : B = π '' {z | 0 < (coordinates g hg z).1 ∧
        (coordinates g hg z).1 ≤ Real.sinh r} := by
      ext q
      constructor
      · intro hq
        obtain ⟨z, rfl⟩ := OrbitSurface.projection_surjective H q
        exact ⟨z, (hcase z).mp hq, rfl⟩
      · rintro ⟨z, hz, rfl⟩
        exact (hcase z).mpr hz
    rw [he]
    exact area_cyclic_positive_half_band g hg r

/-- The exterior component band has exactly its true primitive wall period
times sinh of its actual metric width. The generator and wall are chosen
before all widths. -/
theorem actual_core_exterior_band_area
    (C : Set ℍ) (hInv : Invariant Γ C) (hc : IsClosed C)
    (hconv : GeodesicallyConvex C) (hgeo : LocallyGeodesicBoundary C)
    (hB : IsCompact (boundary Γ C)) (o : ℍ) (ho : o ∈ interior C)
    (x : ℍ) (hx : x ∉ C) :
    let F := connectedComponentIn (imageDomain Γ C)ᶜ (OrbitSurface.projection Γ x)
    let H := componentGroup Γ F x
    ∃ (g : SL(2, ℝ)) (hg : 2 < |Matrix.trace g.val|), H = Subgroup.zpowers g ∧
      range (hyperbolicAxis g hg) =
        frontier (connectedComponentIn (OrbitSurface.projection Γ ⁻¹' F) x) ∧
      ∀ r : ℝ, OrbitSurface.area Γ (F ∩ {q | infDist q (imageDomain Γ C) ≤ r}) =
        ENNReal.ofReal (translationLength g * Real.sinh r) := by
  let : LocallyPathConnectedSpace ℍ := planeCoordinates.symm.locallyPathConnectedSpace
  let : LocallyPathConnectedSpace (OrbitSurface Γ) :=
    (OrbitSurface.isOpenQuotientMap_projection Γ).isQuotientMap.locallyPathConnectedSpace
  let F := connectedComponentIn (imageDomain Γ C)ᶜ (OrbitSurface.projection Γ x)
  let H := componentGroup Γ F x
  let W := connectedComponentIn (OrbitSurface.projection Γ ⁻¹' F) x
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
  obtain ⟨g, hg, hH, sign, hSign, hAxis, hEq⟩ :=
    actual_core_funnel_model_with_axis Γ C hInv hc hconv hgeo hB o ho x hx
  have hAxis' : range (hyperbolicAxis g hg) = frontier W := hAxis
  let E := actualCyclicFunnel H g hg hH sign
  let f := SubgroupLoops.inclusion H Γ (componentGroup_le Γ F x)
  have hFimg : f '' E = F := by
    change f '' actualCyclicFunnel H g hg hH sign = F
    rw [hEq]
    exact inclusion_image_component_eq_region Γ F x hxF
  obtain ⟨i, _, hi⟩ := exists_root_component_wall C hc hconv hgeo o ho x hx
  have hW : W = wallOutside C o ho i :=
    (actual_exterior_lift_component Γ C hInv x hx).trans hi
  have hDist (q : OrbitSurface H) (hq : q ∈ E) :
      infDist (f q) (imageDomain Γ C) = |actualCyclicRadius H g hg hH q| := by
    obtain ⟨z, hz, rfl⟩ := hEq.subset hq
    change infDist (f (OrbitSurface.projection H z)) (imageDomain Γ C) = _
    rw [SubgroupLoops.inclusion_projection]
    change infDist (OrbitSurface.projection Γ z) (OrbitSurface.projection Γ '' C) = _
    rw [OrbitSurface.infDist_projection_image_eq Γ C ⟨o, interior_subset ho⟩ hInv,
      infDist_eq_wall_of_outside C hc hconv o ho i z (hW ▸ hz)]
    have hw : i.val = range (hyperbolicAxis g hg) := by
      rw [hAxis', hW, frontier_wallOutside]
    rw [hw, infDist_hyperbolicAxis, actualCyclicRadius_projection]
    change Real.arsinh |(coordinates g hg z).1| = |Real.arsinh (coordinates g hg z).1|
    exact (abs_arsinh_eq _).symm
  refine ⟨g, hg, hH, hAxis', ?_⟩
  intro r
  let S := E ∩ {q | |actualCyclicRadius H g hg hH q| ≤ r}
  have hS : MeasurableSet S := (actualCyclicFunnel_isOpen H g hg hH sign).measurableSet.inter
    (isClosed_le (actualCyclicRadius_continuous H g hg hH).abs continuous_const).measurableSet
  let Ω := {q : OrbitSurface Γ | infDist q (imageDomain Γ C) ≤ r}
  have he : S = f ⁻¹' Ω ∩ E := by
    ext q
    constructor
    · rintro ⟨hq, hqr⟩
      exact ⟨(hDist q hq).trans_le hqr, hq⟩
    · rintro ⟨hqr, hq⟩
      exact ⟨hq, (hDist q hq).symm.trans_le hqr⟩
  have hImg : f '' S = F ∩ Ω := by
    rw [he, image_preimage_inter, hFimg, inter_comm]
  change OrbitSurface.area Γ (F ∩ Ω) = _
  rw [← hImg, inclusion_component_area_image Γ F x S hS (inter_subset_left.trans hEq.subset)]
  exact actual_cyclic_funnel_band_area H g hg hH sign hSign r

end WP.V5.Local.ConformalWitness.AnchoredHull
