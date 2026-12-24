import Papers.WP.Proof.Geometry.ActualConvexDomainAreaSlices

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups Pointwise Topology
open Set Metric MeasureTheory

namespace WP.Geometry.HyperbolicModel.ConvexDomain

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
variable (C : Set ℍ) (o : ℍ) (ho : o ∈ interior C)
variable (hi : Invariant Γ C) (hc : IsClosed C) (hconv : GeodesicallyConvex C)
  (hgeo : LocallyGeodesicBoundary C)

include hi hc hconv hgeo in
/-- Every measurable old Q piece has a genuine transformed upstairs injective Borel slice. -/
theorem wallOrbitMap_area_slice (A : GL (Fin 2) ℝ)
    (hA : A ∈ wallGeneratedGroup Γ C o ho) (t : Set (Space Γ C)) (ht : MeasurableSet t) :
    MeasurableSet (A • quotientAreaSlice Γ C t) ∧
      InjOn (OrbitSurface.projection (wallEvenSL Γ C o ho)) (A • quotientAreaSlice Γ C t) ∧
      wallOrbitMap Γ C o ho A hA '' t =
        OrbitSurface.projection (wallEvenSL Γ C o ho) '' (A • quotientAreaSlice Γ C t) := by
  let := wallEvenSL_discrete Γ C hi hc hconv hgeo o ho
  have hS := quotientAreaSlice_measurable Γ C hi hc t ht
  have hAS : MeasurableSet (A • quotientAreaSlice Γ C t) := by
    simpa only [preimage_smul_inv] using hS.preimage (measurable_const_smul A⁻¹)
  have hF := wallOrbitMap_isometry Γ C o ho hi hc hconv hgeo A hA
  refine ⟨hAS, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ he
    have hxC := quotientAreaSlice_subset Γ C hi t hx
    have hyC := quotientAreaSlice_subset Γ C hi t hy
    have hproj : restrictedProjection Γ C ⟨x, hxC⟩ =
        restrictedProjection Γ C ⟨y, hyC⟩ := by
      apply hF.injective
      rw [wallOrbitMap_restricted, wallOrbitMap_restricted]
      exact he
    have hxy := OrbitSurface.injOn_fundamentalDomain Γ hx.2 hy.2
      (congrArg Subtype.val hproj)
    rw [hxy]
  · ext y
    constructor
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨x, hxC, hxS, hxp⟩ := exists_quotientAreaSlice_representative Γ C hi t p hp
      refine ⟨A • x, ⟨x, hxS, rfl⟩, ?_⟩
      rw [← hxp, wallOrbitMap_restricted]
    · rintro ⟨_, ⟨x, hxS, rfl⟩, rfl⟩
      let p : C := ⟨x, quotientAreaSlice_subset Γ C hi t hxS⟩
      exact ⟨restrictedProjection Γ C p,
        quotientAreaSlice_project_mem Γ C t p hxS,
        wallOrbitMap_restricted Γ C o ho A hA p⟩

/-- This is canonical E area, with the original physical dx dy/y² normalization. -/
theorem wallOrbitMap_area_image (A : GL (Fin 2) ℝ)
    (hA : A ∈ wallGeneratedGroup Γ C o ho) (t : Set (Space Γ C)) (ht : MeasurableSet t) :
    letI := wallEvenSL_discrete Γ C hi hc hconv hgeo o ho
    letI := wallEvenSL_free Γ C hi hc hconv hgeo o ho
    MeasurableSet (wallOrbitMap Γ C o ho A hA '' t) ∧
      OrbitSurface.area (wallEvenSL Γ C o ho) (wallOrbitMap Γ C o ho A hA '' t) =
        canonicalArea Γ C t := by
  let := wallEvenSL_discrete Γ C hi hc hconv hgeo o ho
  let := wallEvenSL_free Γ C hi hc hconv hgeo o ho
  obtain ⟨hm, hinj, heq⟩ := wallOrbitMap_area_slice Γ C o ho hi hc hconv hgeo A hA t ht
  constructor
  · rw [heq]
    exact hm.image_of_continuousOn_injOn (OrbitSurface.continuous_projection _).continuousOn hinj
  · rw [heq, OrbitSurface.area_image _ hm hinj, measure_smul,
      quotientAreaSlice_volume Γ C hi hc t ht]

/-- Each actual copy pushes its entire old area to canonical E area restricted to its true image. -/
theorem wallOrbitMap_area_map (A : GL (Fin 2) ℝ)
    (hA : A ∈ wallGeneratedGroup Γ C o ho) :
    letI := wallEvenSL_discrete Γ C hi hc hconv hgeo o ho
    letI := wallEvenSL_free Γ C hi hc hconv hgeo o ho
    (canonicalArea Γ C).map (wallOrbitMap Γ C o ho A hA) =
      (OrbitSurface.area (wallEvenSL Γ C o ho)).restrict (range (wallOrbitMap Γ C o ho A hA)) := by
  let := wallEvenSL_discrete Γ C hi hc hconv hgeo o ho
  let := wallEvenSL_free Γ C hi hc hconv hgeo o ho
  have hF := (wallOrbitMap_isometry Γ C o ho hi hc hconv hgeo A hA).continuous.measurable
  ext t ht
  rw [Measure.map_apply hF ht, Measure.restrict_apply ht]
  have heq := (wallOrbitMap_area_image Γ C o ho hi hc hconv hgeo A hA
    ((wallOrbitMap Γ C o ho A hA) ⁻¹' t) (ht.preimage hF)).2
  rw [← heq, image_preimage_eq_inter_range]

variable [Nonempty (boundary Γ C)]

include hi hc hconv hgeo in
/-- The full intersection is the image of the SAME original physical boundary. -/
theorem wallMaps_area_intersection (i : BoundaryWall C) :
    range (wallLeftMap Γ C o ho) ∩ range (wallRightMap Γ C o ho i) =
      wallLeftMap Γ C o ho '' boundary Γ C := by
  let := wallEvenSL_discrete Γ C hi hc hconv hgeo o ho
  have hinj := (wallDoubleMap_isometry Γ C o ho hi hc hconv hgeo i).injective
  have hsides := wallDoubleMap_sides Γ C o ho hi hc hconv hgeo i
  ext y
  constructor
  · rintro ⟨⟨p, rfl⟩, ⟨q, hq⟩⟩
    have hpq : Metric.toGlueL isometry_subtype_coe isometry_subtype_coe p =
        Metric.toGlueR (Φ := (Subtype.val : boundary Γ C → Space Γ C))
          (Ψ := (Subtype.val : boundary Γ C → Space Γ C))
          isometry_subtype_coe isometry_subtype_coe q := by
      apply hinj
      rw [hsides.1, hsides.2]
      exact hq.symm
    have hcases := (WP.Geometry.MetricDouble.left_eq_right_iff (boundary Γ C)
      (isClosed_frontier.preimage continuous_subtype_val) p q).mp hpq
    exact ⟨p, hcases.2, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨⟨p, rfl⟩, p, (wallMaps_boundary Γ C o ho hi hgeo i p hp).symm⟩

/-- Canonical E measure is exactly the sum of the two actual old-copy area pushforwards. -/
theorem wallMaps_area_sum (i : BoundaryWall C) :
    letI := wallEvenSL_discrete Γ C hi hc hconv hgeo o ho
    letI := wallEvenSL_free Γ C hi hc hconv hgeo o ho
    (canonicalArea Γ C).map (wallLeftMap Γ C o ho) +
        (canonicalArea Γ C).map (wallRightMap Γ C o ho i) =
      OrbitSurface.area (wallEvenSL Γ C o ho) := by
  let := wallEvenSL_discrete Γ C hi hc hconv hgeo o ho
  let := wallEvenSL_free Γ C hi hc hconv hgeo o ho
  have hmR : MeasurableSet (range (wallRightMap Γ C o ho i)) := by
    simpa only [image_univ, wallRightMap] using (wallOrbitMap_area_image Γ C o ho hi hc hconv hgeo
      (wallReflection C o ho i) (Subgroup.subset_closure (Or.inl ⟨i, rfl⟩))
      univ MeasurableSet.univ).1
  have hnull : AEDisjoint (OrbitSurface.area (wallEvenSL Γ C o ho))
      (range (wallLeftMap Γ C o ho)) (range (wallRightMap Γ C o ho i)) := by
    change OrbitSurface.area _ (_ ∩ _) = 0
    rw [wallMaps_area_intersection Γ C o ho hi hc hconv hgeo i]
    exact (wallOrbitMap_area_image Γ C o ho hi hc hconv hgeo 1
      (wallGeneratedGroup Γ C o ho).one_mem (boundary Γ C)
      (isClosed_frontier.preimage continuous_subtype_val).measurableSet).2.trans
        (boundary_area_zero Γ C hi hc hgeo)
  have hLmap : (canonicalArea Γ C).map (wallLeftMap Γ C o ho) =
      (OrbitSurface.area (wallEvenSL Γ C o ho)).restrict (range (wallLeftMap Γ C o ho)) := by
    simpa only [wallLeftMap] using wallOrbitMap_area_map Γ C o ho hi hc hconv hgeo 1
      (wallGeneratedGroup Γ C o ho).one_mem
  have hRmap : (canonicalArea Γ C).map (wallRightMap Γ C o ho i) =
      (OrbitSurface.area (wallEvenSL Γ C o ho)).restrict
        (range (wallRightMap Γ C o ho i)) := by
    simpa only [wallRightMap] using wallOrbitMap_area_map Γ C o ho hi hc hconv hgeo
      (wallReflection C o ho i) (Subgroup.subset_closure (Or.inl ⟨i, rfl⟩))
  rw [hLmap, hRmap]
  rw [← Measure.restrict_union₀ hnull hmR.nullMeasurableSet,
    wallMaps_whole_cover Γ C o ho hi hc hconv hgeo i, Measure.restrict_univ]

/-- Total canonical E area is exactly twice the old Q area in the honest two-copy branch. -/
theorem wallMaps_area_univ (i : BoundaryWall C) :
    letI := wallEvenSL_discrete Γ C hi hc hconv hgeo o ho
    letI := wallEvenSL_free Γ C hi hc hconv hgeo o ho
    OrbitSurface.area (wallEvenSL Γ C o ho) univ = 2 * canonicalArea Γ C univ := by
  let := wallEvenSL_discrete Γ C hi hc hconv hgeo o ho
  let := wallEvenSL_free Γ C hi hc hconv hgeo o ho
  have hL : Measurable (wallLeftMap Γ C o ho) :=
    (wallOrbitMap_isometry Γ C o ho hi hc hconv hgeo 1
      (wallGeneratedGroup Γ C o ho).one_mem).continuous.measurable
  have hR : Measurable (wallRightMap Γ C o ho i) :=
    (wallOrbitMap_isometry Γ C o ho hi hc hconv hgeo (wallReflection C o ho i)
      (Subgroup.subset_closure (Or.inl ⟨i, rfl⟩))).continuous.measurable
  have heq := congrArg (fun μ : Measure (OrbitSurface (wallEvenSL Γ C o ho)) => μ univ)
    (wallMaps_area_sum Γ C o ho hi hc hconv hgeo i)
  simpa only [Measure.add_apply, Measure.map_apply hL MeasurableSet.univ,
    Measure.map_apply hR MeasurableSet.univ, preimage_univ, two_mul] using heq.symm

local notation "D" => Metric.GlueSpace (Φ := (Subtype.val : boundary Γ C → Space Γ C))
  (Ψ := (Subtype.val : boundary Γ C → Space Γ C)) isometry_subtype_coe isometry_subtype_coe
local notation "L" => Metric.toGlueL (Φ := (Subtype.val : boundary Γ C → Space Γ C))
  (Ψ := (Subtype.val : boundary Γ C → Space Γ C)) isometry_subtype_coe isometry_subtype_coe
local notation "R" => Metric.toGlueR (Φ := (Subtype.val : boundary Γ C → Space Γ C))
  (Ψ := (Subtype.val : boundary Γ C → Space Γ C)) isometry_subtype_coe isometry_subtype_coe

/-- Sum of original copy areas on the Borel space of the SAME old glued metric. -/
def wallDoubleArea : letI : MeasurableSpace D := borel D
    Measure D := by
  letI : MeasurableSpace D := borel D
  exact (canonicalArea Γ C).map L + (canonicalArea Γ C).map R

/-- The original whole isometry sends this actual doubled area to canonical E area. -/
theorem wallDoubleArea_map (i : BoundaryWall C) :
    letI := wallEvenSL_discrete Γ C hi hc hconv hgeo o ho
    letI := wallEvenSL_free Γ C hi hc hconv hgeo o ho
    letI : MeasurableSpace D := borel D
    letI : BorelSpace D := ⟨rfl⟩
    (wallDoubleArea Γ C).map (wallDoubleEquiv Γ C o ho hi hc hconv hgeo i) =
      OrbitSurface.area (wallEvenSL Γ C o ho) := by
  let := wallEvenSL_discrete Γ C hi hc hconv hgeo o ho
  let := wallEvenSL_free Γ C hi hc hconv hgeo o ho
  let : MeasurableSpace D := borel D
  let : BorelSpace D := ⟨rfl⟩
  let e := wallDoubleEquiv Γ C o ho hi hc hconv hgeo i
  have he : Measurable e := e.continuous.measurable
  have hL : Measurable L :=
    (Metric.toGlueL_isometry isometry_subtype_coe isometry_subtype_coe).continuous.measurable
  have hR : Measurable R :=
    (Metric.toGlueR_isometry isometry_subtype_coe isometry_subtype_coe).continuous.measurable
  have hsides := wallDoubleMap_sides Γ C o ho hi hc hconv hgeo i
  have hforward := wallDoubleEquiv_whole_forward Γ C o ho hi hc hconv hgeo i
  have hLcomp : e ∘ L = wallLeftMap Γ C o ho := by
    funext p
    rw [Function.comp_apply, congrFun hforward]
    exact hsides.1 p
  have hRcomp : e ∘ R = wallRightMap Γ C o ho i := by
    funext p
    rw [Function.comp_apply, congrFun hforward]
    exact hsides.2 p
  change ((canonicalArea Γ C).map L + (canonicalArea Γ C).map R).map e = _
  rw [Measure.map_add _ _ he, Measure.map_map he hL, Measure.map_map he hR, hLcomp, hRcomp]
  exact wallMaps_area_sum Γ C o ho hi hc hconv hgeo i

theorem wallDoubleEquiv_measurePreserving (i : BoundaryWall C) :
    letI := wallEvenSL_discrete Γ C hi hc hconv hgeo o ho
    letI := wallEvenSL_free Γ C hi hc hconv hgeo o ho
    letI : MeasurableSpace D := borel D
    letI : BorelSpace D := ⟨rfl⟩
    MeasurePreserving (wallDoubleEquiv Γ C o ho hi hc hconv hgeo i)
      (wallDoubleArea Γ C) (OrbitSurface.area (wallEvenSL Γ C o ho)) := by
  let := wallEvenSL_discrete Γ C hi hc hconv hgeo o ho
  let := wallEvenSL_free Γ C hi hc hconv hgeo o ho
  let : MeasurableSpace D := borel D
  let : BorelSpace D := ⟨rfl⟩
  exact ⟨(wallDoubleEquiv Γ C o ho hi hc hconv hgeo i).continuous.measurable,
    wallDoubleArea_map Γ C o ho hi hc hconv hgeo i⟩

omit [Nonempty (boundary Γ C)] in
/-- Empty actual B uses one unchanged copy, and has the canonical E measure. -/
theorem wallEmpty_area_map (hB : boundary Γ C = ∅) :
    letI := wallEvenSL_discrete Γ C hi hc hconv hgeo o ho
    letI := wallEvenSL_free Γ C hi hc hconv hgeo o ho
    (canonicalArea Γ C).map (wallLeftMap Γ C o ho) =
      OrbitSurface.area (wallEvenSL Γ C o ho) := by
  let := wallEvenSL_discrete Γ C hi hc hconv hgeo o ho
  let := wallEvenSL_free Γ C hi hc hconv hgeo o ho
  have hsurj : Function.Surjective (wallLeftMap Γ C o ho) := by
    intro y
    obtain ⟨p, hp⟩ := (wallEmptyEquiv Γ C o ho hi hc hconv hgeo hB).surjective y
    have hforward := congrFun (wallEmptyEquiv_whole_forward Γ C o ho hi hc hconv hgeo hB) p
    exact ⟨p, hforward.symm.trans hp⟩
  have hrange : range (wallLeftMap Γ C o ho) = univ := range_eq_univ.mpr hsurj
  have hmap : (canonicalArea Γ C).map (wallLeftMap Γ C o ho) =
      (OrbitSurface.area (wallEvenSL Γ C o ho)).restrict (range (wallLeftMap Γ C o ho)) := by
    simpa only [wallLeftMap] using wallOrbitMap_area_map Γ C o ho hi hc hconv hgeo 1
      (wallGeneratedGroup Γ C o ho).one_mem
  rwa [hrange, Measure.restrict_univ] at hmap

omit [Nonempty (boundary Γ C)] in
theorem wallEmpty_area_univ (hB : boundary Γ C = ∅) :
    letI := wallEvenSL_discrete Γ C hi hc hconv hgeo o ho
    letI := wallEvenSL_free Γ C hi hc hconv hgeo o ho
    OrbitSurface.area (wallEvenSL Γ C o ho) univ = canonicalArea Γ C univ := by
  let := wallEvenSL_discrete Γ C hi hc hconv hgeo o ho
  let := wallEvenSL_free Γ C hi hc hconv hgeo o ho
  have hL : Measurable (wallLeftMap Γ C o ho) :=
    (wallOrbitMap_isometry Γ C o ho hi hc hconv hgeo 1
      (wallGeneratedGroup Γ C o ho).one_mem).continuous.measurable
  have heq := congrArg (fun μ : Measure (OrbitSurface (wallEvenSL Γ C o ho)) => μ univ)
    (wallEmpty_area_map Γ C o ho hi hc hconv hgeo hB)
  simpa only [Measure.map_apply hL MeasurableSet.univ, preimage_univ] using heq.symm

end WP.Geometry.HyperbolicModel.ConvexDomain
