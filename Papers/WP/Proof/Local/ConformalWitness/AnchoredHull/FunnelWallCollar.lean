import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.FunnelWallModel
import Papers.WP.Proof.Local.FunnelMover.WallExteriorProjection
import Papers.WP.Proof.Geometry.ActualCylinderRelativeArea.ComponentClosure
import Papers.WP.Proof.Geometry.ActualCyclicTubeProduct
import Papers.WP.Proof.Geometry.ActualCutTrimmedMass.ActualTrimmedPrimitiveCollars
import Papers.WP.Proof.Geometry.CompactPhysicalCoreBoundary.Simplicity
import Papers.WP.Proof.Geometry.PrimitiveStandardCollars
import Papers.WP.Proof.Geometry.ActualCoreDoubleSeam.Chamber

/-! A full actual funnel and an inward collar of its own wall share
a single embedded cyclic cover. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups Topology
open Set Metric Topology

namespace WP.V5.Local.ConformalWitness.AnchoredHull

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain
open Axial Classification CyclicCoordinates PrimitiveAxisBridge FreeLoops
open WP.Geometry.HyperbolicCollar WP.External.HyperbolicPacking
open WP.V5.Stage1.CompactCoreBoundary WP.V5.Stage1.CyclicMetric WP.V5.Stage1.FermiCollar
open WP.V5.Stage1.CylinderCompact WP.V5.Stage1.CylinderCalibration
open WP.V5.Local.FunnelConfinement WP.V5.Local.FunnelMover

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

private theorem cyclic_memTube_iff_abs_radius
    (g : SL(2, ℝ)) (hg : 2 < |Matrix.trace g.val|)
    [DiscreteTopology (Subgroup.zpowers g)] (w : ℝ) (p : OrbitSurface (Subgroup.zpowers g)) :
    p ∈ cyclicTube g hg w ↔ |actualCyclicRadius (Subgroup.zpowers g) g hg rfl p| < w := by
  obtain ⟨z, rfl⟩ := OrbitSurface.projection_surjective (Subgroup.zpowers g) p
  rw [cyclicTube_coordinate_iff, quotientHomeomorph_projection]
  let a := (coordinates g hg z).1
  change a ∈ Ioo (-Real.sinh w) (Real.sinh w) ↔ |Real.arsinh a| < w
  rw [mem_Ioo, abs_lt]
  have hneg : -w < Real.arsinh a ↔ -Real.sinh w < a := by
    rw [← Real.sinh_lt_sinh, Real.sinh_neg, Real.sinh_arsinh]
  have hpos : Real.arsinh a < w ↔ a < Real.sinh w := by
    rw [← Real.sinh_lt_sinh, Real.sinh_arsinh]
  rw [hneg, hpos]

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
private theorem cyclic_tube_inward_preconnected
    (g : SL(2, ℝ)) (hg : 2 < |Matrix.trace g.val|)
    [DiscreteTopology (Subgroup.zpowers g)] (sign w : ℝ) (hs : sign ≠ 0) :
    IsPreconnected (cyclicTube g hg w ∩
      {p | sign * actualCyclicRadius (Subgroup.zpowers g) g hg rfl p < 0}) := by
  let e := quotientHomeomorph g hg
  have hcoord (p : OrbitSurface (Subgroup.zpowers g)) :
      actualCyclicRadius (Subgroup.zpowers g) g hg rfl p = Real.arsinh (e p).1 := by
    obtain ⟨z, rfl⟩ := OrbitSurface.projection_surjective (Subgroup.zpowers g) p
    rfl
  let I := Ioo (-Real.sinh w) (Real.sinh w)
  have hpre (D : Set ℝ) (hD : IsPreconnected (I ∩ D)) (hD' : ∀ x : ℝ,
      x ∈ D ↔ sign * Real.arsinh x < 0) :
      IsPreconnected (cyclicTube g hg w ∩
        {p | sign * actualCyclicRadius (Subgroup.zpowers g) g hg rfl p < 0}) := by
    have hEq : cyclicTube g hg w ∩
        {p | sign * actualCyclicRadius (Subgroup.zpowers g) g hg rfl p < 0} =
        e.symm '' ((I ∩ D) ×ˢ (univ : Set (AddCircle (translationLength g)))) := by
      rw [Homeomorph.image_symm]
      ext p
      change (p ∈ cyclicTube g hg w ∧ sign * actualCyclicRadius (Subgroup.zpowers g) g hg rfl p < 0)
        ↔ (((e p).1 ∈ I ∧ (e p).1 ∈ D) ∧ (e p).2 ∈ (univ : Set _))
      rw [cyclicTube_coordinate_iff, hcoord, hD']
      simp [e, I]
    rw [hEq]
    exact (hD.prod isPreconnected_univ).image _ e.symm.continuous.continuousOn
  rcases lt_or_gt_of_ne hs with hneg | hpos
  · apply hpre (Ioi 0) (((convex_Ioo _ _).inter (convex_Ioi _)).isPreconnected)
    intro x
    change 0 < x ↔ sign * Real.arsinh x < 0
    have h : sign * Real.arsinh x < 0 ↔ 0 < Real.arsinh x := by
      simpa using (mul_lt_mul_left_of_neg hneg :
        sign * Real.arsinh x < sign * 0 ↔ 0 < Real.arsinh x)
    exact Real.arsinh_pos_iff.symm.trans h.symm
  · apply hpre (Iio 0) (((convex_Ioo _ _).inter (convex_Iio _)).isPreconnected)
    intro x
    change x < 0 ↔ sign * Real.arsinh x < 0
    have h : sign * Real.arsinh x < 0 ↔ Real.arsinh x < 0 := by
      simpa using (mul_lt_mul_iff_right₀ hpos :
        sign * Real.arsinh x < sign * 0 ↔ Real.arsinh x < 0)
    exact Real.arsinh_neg_iff.symm.trans h.symm

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
private theorem imageDomain_closure_interior (C : Set ℍ)
    (hInv : Invariant Γ C) (hc : IsClosed C) (hconv : GeodesicallyConvex C)
    (o : ℍ) (ho : o ∈ interior C) :
    closure (interior (imageDomain Γ C)) = imageDomain Γ C := by
  refine (closure_minimal interior_subset (imageDomain_closed Γ C hInv hc)).antisymm ?_
  have he := WP.V5.Stage1.CoreDoubleSeam.closure_interior_domain C hc hconv o ho
  calc
    imageDomain Γ C = OrbitSurface.projection Γ '' closure (interior C) := by rw [he]; rfl
    _ ⊆ closure (OrbitSurface.projection Γ '' interior C) :=
      image_closure_subset_closure_image (OrbitSurface.continuous_projection Γ)
    _ ⊆ closure (interior (imageDomain Γ C)) := by
      exact closure_mono (interior_maximal (image_mono interior_subset)
        ((OrbitSurface.isOpenQuotientMap_projection Γ).isOpenMap _ isOpen_interior))

private theorem cyclic_funnel_image_and_fibres
    (F : Set (OrbitSurface Γ)) (x : ℍ) (hx : OrbitSurface.projection Γ x ∈ F)
    [PathConnectedSpace F] (γ : Γ)
    (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    (hH : componentGroup Γ F x = Subgroup.zpowers (γ : SL(2, ℝ))) (sign : ℝ)
    (hE : actualCyclicFunnel (componentGroup Γ F x) γ hγ hH sign =
      OrbitSurface.projection (componentGroup Γ F x) ''
        connectedComponentIn (OrbitSurface.projection Γ ⁻¹' F) x) :
    let E := actualCyclicFunnel (Subgroup.zpowers (γ : SL(2, ℝ))) γ hγ rfl sign
    cyclicInclusion Γ γ '' E = F ∧ InjOn (cyclicInclusion Γ γ) E := by
  let H := componentGroup Γ F x
  let Z := Subgroup.zpowers (γ : SL(2, ℝ))
  let W := connectedComponentIn (OrbitSurface.projection Γ ⁻¹' F) x
  let E := actualCyclicFunnel Z γ hγ rfl sign
  have hE_pre : OrbitSurface.projection Z ⁻¹' E = W := by
    change OrbitSurface.projection H ⁻¹' actualCyclicFunnel H γ hγ hH sign = W
    rw [hE]
    exact preimage_imageDomain H W (componentGroup_invariant Γ F x)
  have hEZ : E = OrbitSurface.projection Z '' W := by
    rw [← hE_pre, image_preimage_eq _ (OrbitSurface.projection_surjective Z)]
  constructor
  · change cyclicInclusion Γ γ '' E = F
    rw [hEZ, image_image]
    have him := inclusion_image_component_eq_region Γ F x hx
    rw [image_image] at him
    exact him
  · change InjOn (cyclicInclusion Γ γ) E
    rw [hEZ]
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ h
    rw [cyclicInclusion_projection, cyclicInclusion_projection] at h
    obtain ⟨a, ha⟩ := (OrbitSurface.projection_eq_iff H p q).mp
      ((component_projection_eq_iff Γ F x p q hp hq).mpr h)
    exact (OrbitSurface.projection_eq_iff Z p q).mpr
      ⟨⟨a, by change (a : SL(2, ℝ)) ∈ Subgroup.zpowers (γ : SL(2, ℝ)); rw [← hH]; exact a.property⟩, ha⟩


private theorem cyclic_core_tube_geometry (C : Set ℍ) (hInv : Invariant Γ C)
    (hc : IsClosed C) (hgeo : LocallyGeodesicBoundary C) (hB : IsCompact (boundary Γ C))
    (γ : Γ) (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    (hPrim : ∀ η : Γ, ∀ m : ℕ, 2 ≤ m → η ^ m ≠ γ)
    (hAxis : range (hyperbolicAxis γ hγ) ⊆ frontier C) (sign : ℝ) (hs : sign ≠ 0) :
    let := cyclic_discreteTopology γ hγ
    let w := Real.arsinh (1 / Real.sinh (translationLength (γ : SL(2, ℝ)) / 2))
    let j := cyclicInclusion Γ γ
    let S := cyclicTube γ hγ w
    let r := fun p => sign * actualCyclicRadius (Subgroup.zpowers (γ : SL(2, ℝ))) γ hγ rfl p
    InjOn j S ∧
      (∀ p ∈ S, j p ∈ frontier (imageDomain Γ C) ↔ r p = 0) := by
  let := cyclic_discreteTopology γ hγ
  let Z := Subgroup.zpowers (γ : SL(2, ℝ))
  let w := Real.arsinh (1 / Real.sinh (translationLength (γ : SL(2, ℝ)) / 2))
  let j := cyclicInclusion Γ γ
  let S := cyclicTube γ hγ w
  let r := fun p => sign * actualCyclicRadius Z γ hγ rfl p
  let u := primitiveAxis Γ γ hγ hPrim
  let c := Classes.classOf Γ u
  let P := OrbitSurface.projection Γ
  let D := imageDomain Γ C
  have hw (l : ℝ) (hl : 0 < l) : 0 < Real.arsinh (1 / Real.sinh (l / 2)) :=
    Real.arsinh_pos_iff.mpr (div_pos zero_lt_one (Real.sinh_pos_iff.mpr (by positivity)))
  have hw' : 0 < w := hw _ u.period_pos
  have hUsimple := primitiveLoop_simple_of_period_inj Γ u
    (boundary_axis_injOn Γ C hInv hgeo u hAxis)
  have hInj : InjOn j S := simple_lift_cyclicInclusion_injOn Γ (primitiveLoop Γ u) hUsimple
    (primitiveLift Γ u) (fun _ => rfl) γ
    (by simpa only [u, primitiveAxis, MulEquiv.symm_apply_apply] using primitiveLift_endpoints Γ u) hγ
  refine ⟨hInj, ?_⟩
  have hAboundary : Classes.trace Γ c ⊆ frontier D := by
    rw [Classes.trace_classOf]
    rintro _ ⟨q, hq, rfl⟩
    change q ∈ P ⁻¹' frontier D
    rw [preimage_frontier Γ C hInv]
    exact hAxis hq
  have hTube : j '' S = {q | infDist q (Classes.trace Γ c) < w} := by
    rw [Classes.trace_classOf]
    exact image_cyclicTube Γ γ hγ w
  have hZ (p : OrbitSurface Z) (hp : p ∈ S) :
      p ∈ OrbitSurface.projection Z '' range (hyperbolicAxis γ hγ) ↔ r p = 0 := by
    have he := cyclicTubeProduct_zero_iff γ hγ w ⟨p, hp⟩
    change p ∈ OrbitSurface.projection Z '' range (hyperbolicAxis γ hγ) ↔
      (quotientHomeomorph γ hγ p).1 = 0 at he
    rw [he]
    obtain ⟨z, rfl⟩ := OrbitSurface.projection_surjective Z p
    rw [quotientHomeomorph_projection]
    change (coordinates γ hγ z).1 = 0 ↔ sign * Real.arsinh (coordinates γ hγ z).1 = 0
    simp only [mul_eq_zero, hs, false_or, Real.arsinh_eq_zero_iff]
  intro p hp
  constructor
  · intro hpFront
    rw [← boundaryClasses_union Γ C hInv hc hgeo hB] at hpFront
    obtain ⟨d, hdN, hpd⟩ := mem_iUnion₂.mp hpFront
    by_cases he : d = c
    · rw [he, Classes.trace_classOf] at hpd
      obtain ⟨z, hz, hz'⟩ := hpd
      let q := OrbitSurface.projection Z z
      have hqA : q ∈ OrbitSurface.projection Z '' range (hyperbolicAxis γ hγ) := ⟨z, hz, rfl⟩
      have hq : q ∈ S := (infDist_zero_of_mem hqA).trans_lt hw'
      have hqp : q = p := hInj hq hp hz'
      exact (hZ p hp).mp (hqp ▸ hqA)
    · let v := Classes.representative Γ d
      have hvB := (mem_boundaryClasses Γ C hInv hc hgeo hB d).mp hdN
      have hv : range v.axis ⊆ frontier C := by
        intro q hq
        rw [← preimage_frontier Γ C hInv]
        exact hvB ⟨q, hq, rfl⟩
      have hVsimple := primitiveLoop_simple_of_period_inj Γ v
        (boundary_axis_injOn Γ C hInv hgeo v hv)
      have hDis := boundary_class_traces_disjoint Γ C hInv hgeo ⟨c, hAboundary⟩ ⟨d, hvB⟩
        (fun hid => he (congrArg Subtype.val hid).symm)
      have hDis' : Disjoint (P '' range u.axis) (P '' range v.axis) := by
        rw [← Classes.trace_classOf, ← Classes.trace_classOf, Classes.class_representative]
        exact hDis
      have hMetric := primitiveAxis_standard_collars_disjoint Γ u v hUsimple hVsimple hDis'
      have hpMetric : infDist (j p) (P '' range u.axis) < w := by
        have hMem : j p ∈ j '' S := mem_image_of_mem j hp
        rw [hTube, Classes.trace_classOf] at hMem
        exact hMem
      exact False.elim (Set.disjoint_left.mp hMetric hpMetric
        (show infDist (j p) (P '' range v.axis) < _ from
          (infDist_zero_of_mem hpd).trans_lt (hw _ v.period_pos)))
  · intro hz
    obtain ⟨z, hz, hz'⟩ := (hZ p hp).mpr hz
    apply hAboundary
    rw [Classes.trace_classOf]
    exact ⟨z, hz, congrArg j hz'⟩


/-- An actual convex core exterior component, its wall, and a uniform
inward collar are realized by one open embedding of its actual cyclic
quotient. The inward and outward pieces are distinguished by the actual
signed radius on the same chart. -/
theorem actual_core_funnel_full_collar_geometry
    (C : Set ℍ) (hInv : Invariant Γ C) (hc : IsClosed C)
    (hconv : GeodesicallyConvex C) (hgeo : LocallyGeodesicBoundary C)
    (hB : IsCompact (boundary Γ C)) (o : ℍ) (ho : o ∈ interior C)
    (x : ℍ) (hx : x ∉ C) :
    let D := imageDomain Γ C
    let F := connectedComponentIn Dᶜ (OrbitSurface.projection Γ x)
    ∃ (γ : Γ) (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|) (sign : ℝ),
      sign ≠ 0 ∧ ∃ a < (0 : ℝ),
      let Z := Subgroup.zpowers (γ : SL(2, ℝ))
      let j := cyclicInclusion Γ γ
      let r := fun q => sign * actualCyclicRadius Z γ hγ rfl q
      IsOpenEmbedding (fun q : {q : OrbitSurface Z | a < r q} => j q.val) ∧
        j '' {q | 0 < r q} = F ∧
        (∀ q, a < r q →
          (j q ∈ interior D ↔ r q < 0) ∧
          (j q ∈ frontier D ↔ r q = 0)) ∧
        range (hyperbolicAxis γ hγ) =
          frontier (connectedComponentIn (OrbitSurface.projection Γ ⁻¹' F) x) ∧
        (∀ η : Γ, ∀ m : ℕ, 2 ≤ m → η ^ m ≠ γ) ∧
        ∀ q, a < r q → r q ≤ 0 →
          infDist (j q) (OrbitSurface.projection Γ '' range (hyperbolicAxis γ hγ)) <
            Real.arsinh (1 / Real.sinh (translationLength (γ : SL(2, ℝ)) / 2)) := by
  let D := imageDomain Γ C
  let F := connectedComponentIn Dᶜ (OrbitSurface.projection Γ x)
  let : LocallyPathConnectedSpace (OrbitSurface Γ) :=
    (OrbitSurface.isOpenQuotientMap_projection Γ).isQuotientMap.locallyPathConnectedSpace
  have hDClosed : IsClosed D := imageDomain_closed Γ C hInv hc
  have hxD : OrbitSurface.projection Γ x ∈ Dᶜ := by
    change x ∈ OrbitSurface.projection Γ ⁻¹' Dᶜ
    rw [preimage_compl, preimage_imageDomain Γ C hInv]
    exact hx
  have hxF : OrbitSurface.projection Γ x ∈ F := mem_connectedComponentIn hxD
  have hFOpen : IsOpen F := hDClosed.isOpen_compl.connectedComponentIn
  let : PathConnectedSpace F := isPathConnected_iff_pathConnectedSpace.mp
    (hFOpen.isConnected_iff_isPathConnected.mp ⟨⟨_, hxF⟩, isPreconnected_connectedComponentIn⟩)
  obtain ⟨γ, hγ, hH, sign, hs, hPrim, hAxis, hFunnel⟩ :=
    actual_core_funnel_model_with_primitive Γ C hInv hc hconv hgeo hB o ho x hx
  let Z := Subgroup.zpowers (γ : SL(2, ℝ))
  let j := cyclicInclusion Γ γ
  let r := fun q => sign * actualCyclicRadius Z γ hγ rfl q
  let I := {q | r q < 0}
  let E := {q | 0 < r q}
  let := cyclic_discreteTopology γ hγ
  let L := translationLength (γ : SL(2, ℝ))
  let w := Real.arsinh (1 / Real.sinh (L / 2))
  let S := cyclicTube γ hγ w
  have hw : 0 < w := Real.arsinh_pos_iff.mpr (div_pos zero_lt_one
    (Real.sinh_pos_iff.mpr (div_pos (translationLength_pos γ hγ) (by norm_num))))
  obtain ⟨i, _, hi⟩ := exists_root_component_wall C hc hconv hgeo o ho x hx
  have hWall : range (hyperbolicAxis γ hγ) = i.val := by
    change range (conjugateAxis (conjugator (γ : SL(2, ℝ)) hγ)) = i.val
    rw [hAxis, actual_exterior_lift_component Γ C hInv x hx, hi, frontier_wallOutside]
  have hAxisSub : range (hyperbolicAxis γ hγ) ⊆ frontier C := hWall ▸ i.property.choose_spec.2
  obtain ⟨hSI, hSFront⟩ := cyclic_core_tube_geometry Γ C hInv hc hgeo hB γ hγ hPrim hAxisSub sign hs
  obtain ⟨hEF, hEI⟩ := cyclic_funnel_image_and_fibres Γ F x hxF γ hγ hH sign hFunnel
  have hEdis (q : OrbitSurface Z) (hq : q ∈ E) : j q ∉ D := by
    apply connectedComponentIn_subset Dᶜ (OrbitSurface.projection Γ x)
    change j q ∈ F
    rw [← hEF]
    exact mem_image_of_mem j hq
  have hSOpen : IsOpen S := isOpen_lt (continuous_infDist_pt _) continuous_const
  have hSDense : ((j '' (S ∩ I)) ∩ interior D).Nonempty := by
    let p := OrbitSurface.projection Z (hyperbolicAxis γ hγ 0)
    have hpAxis : p ∈ OrbitSurface.projection Z '' range (hyperbolicAxis γ hγ) := ⟨_, mem_range_self 0, rfl⟩
    have hpS : p ∈ S := (infDist_zero_of_mem hpAxis).trans_lt hw
    have hpD : j p ∈ D := ⟨hyperbolicAxis γ hγ 0, hc.frontier_subset (hAxisSub (mem_range_self 0)), rfl⟩
    have hpcl : j p ∈ closure (interior D) := (imageDomain_closure_interior Γ C hInv hc hconv o ho).symm ▸ hpD
    have hSn : j '' S ∈ 𝓝 (j p) :=
      ((cyclicInclusion_isOpenMap Γ γ) S hSOpen).mem_nhds (mem_image_of_mem j hpS)
    obtain ⟨z, ⟨q, hqS, rfl⟩, hqD⟩ := mem_closure_iff_nhds.mp hpcl _ hSn
    have hqI : q ∈ I := by
      change r q < 0
      rcases lt_trichotomy (r q) 0 with h | h | h
      · exact h
      · exact (Set.disjoint_left.mp disjoint_interior_frontier hqD ((hSFront q hqS).mpr h)).elim
      · exact (hEdis q h (interior_subset hqD)).elim
    exact ⟨j q, mem_image_of_mem j ⟨hqS, hqI⟩, hqD⟩
  have hSInner : j '' (S ∩ I) ⊆ interior D := by
    have hPre : IsPreconnected (j '' (S ∩ I)) :=
      (cyclic_tube_inward_preconnected γ hγ sign w hs).image j j.continuous.continuousOn
    apply hPre.subset_left_of_subset_union isOpen_interior hDClosed.isOpen_compl
      (disjoint_compl_right.mono_left interior_subset) _ hSDense
    rintro p ⟨q, ⟨hqS, hqI⟩, rfl⟩
    by_cases hq : j q ∈ interior D
    · exact Or.inl hq
    right
    intro hqD
    have hfr : j q ∈ frontier D := by
      rw [hDClosed.frontier_eq]
      exact ⟨hqD, hq⟩
    exact (ne_of_lt hqI) ((hSFront q hqS).mp hfr)
  let a := -|sign| * w
  have ha : a < 0 := mul_neg_of_neg_of_pos (neg_neg_of_pos (abs_pos.mpr hs)) hw
  let U := {q | a < r q}
  have hUS (q : OrbitSurface Z) (hq : q ∈ U) (hqE : q ∉ E) : q ∈ S := by
    apply (cyclic_memTube_iff_abs_radius γ hγ w q).mpr
    have hlt : |r q| < |sign| * w := by
      rw [abs_of_nonpos (le_of_not_gt hqE)]
      change -|sign| * w < r q at hq
      linarith
    change |sign * actualCyclicRadius Z γ hγ rfl q| < _ at hlt
    rw [abs_mul] at hlt
    exact (mul_lt_mul_iff_right₀ (abs_pos.mpr hs)).mp hlt
  have hCases (q : OrbitSurface Z) (hq : q ∈ U) :
      (j q ∈ interior D ↔ r q < 0) ∧ (j q ∈ frontier D ↔ r q = 0) := by
    by_cases hqE : q ∈ E
    · have hn := hEdis q hqE
      exact ⟨iff_of_false (fun hi => hn (interior_subset hi)) (not_lt_of_ge hqE.le),
        iff_of_false (fun hf => hn (hDClosed.frontier_subset hf)) hqE.ne'⟩
    have hqS := hUS q hq hqE
    refine ⟨⟨?_, fun hi => hSInner (mem_image_of_mem j ⟨hqS, hi⟩)⟩, hSFront q hqS⟩
    intro hi
    have hne : r q ≠ 0 := fun he =>
      Set.disjoint_left.mp disjoint_interior_frontier hi ((hSFront q hqS).mpr he)
    exact lt_of_le_of_ne (le_of_not_gt hqE) hne
  have hInj : InjOn j U := by
    intro p hp q hq he
    by_cases hpE : p ∈ E
    · by_cases hqE : q ∈ E
      · exact hEI hpE hqE he
      · have hqD : j q ∈ D := by
          rcases lt_or_eq_of_le (le_of_not_gt (show ¬ 0 < r q from hqE)) with h | h
          · exact interior_subset ((hCases q hq).1.mpr h)
          · exact hDClosed.frontier_subset ((hCases q hq).2.mpr h)
        exact (hEdis p hpE (he.symm ▸ hqD)).elim
    by_cases hqE : q ∈ E
    · have hpD : j p ∈ D := by
        rcases lt_or_eq_of_le (le_of_not_gt (show ¬ 0 < r p from hpE)) with h | h
        · exact interior_subset ((hCases p hp).1.mpr h)
        · exact hDClosed.frontier_subset ((hCases p hp).2.mpr h)
      exact (hEdis q hqE (he ▸ hpD)).elim
    · exact hSI (hUS p hp hpE) (hUS q hq hqE) he
  refine ⟨γ, hγ, sign, hs, a, ha, ?_, hEF, hCases, hAxis, hPrim, ?_⟩
  · have hU : IsOpen U := isOpen_lt continuous_const
      (continuous_const.mul (actualCyclicRadius_continuous Z γ hγ rfl))
    apply IsOpenEmbedding.of_continuous_injective_isOpenMap
    · exact j.continuous.comp continuous_subtype_val
    · intro p q hpq
      exact Subtype.ext (hInj p.property q.property hpq)
    · exact (cyclicInclusion_isOpenMap Γ γ).comp hU.isOpenMap_subtype_val
  · intro q hq hn
    have hmem : j q ∈ j '' S := mem_image_of_mem j (hUS q hq (not_lt_of_ge hn))
    rw [image_cyclicTube] at hmem
    exact hmem

/-- The open embedded chart distinguishes the actual inward collar,
the wall, and the entire outward funnel by the sign of the radius. -/
theorem actual_core_funnel_full_collar
    (C : Set ℍ) (hInv : Invariant Γ C) (hc : IsClosed C)
    (hconv : GeodesicallyConvex C) (hgeo : LocallyGeodesicBoundary C)
    (hB : IsCompact (boundary Γ C)) (o : ℍ) (ho : o ∈ interior C)
    (x : ℍ) (hx : x ∉ C) :
    let D := imageDomain Γ C
    let F := connectedComponentIn Dᶜ (OrbitSurface.projection Γ x)
    ∃ (γ : Γ) (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|) (sign : ℝ),
      sign ≠ 0 ∧ ∃ a < (0 : ℝ),
      let Z := Subgroup.zpowers (γ : SL(2, ℝ))
      let j := cyclicInclusion Γ γ
      let r := fun q => sign * actualCyclicRadius Z γ hγ rfl q
      IsOpenEmbedding (fun q : {q : OrbitSurface Z | a < r q} => j q.val) ∧
        j '' {q | 0 < r q} = F ∧
        ∀ q, a < r q →
          (j q ∈ interior D ↔ r q < 0) ∧
          (j q ∈ frontier D ↔ r q = 0) := by
  obtain ⟨γ, hγ, sign, hs, a, ha, hEmb, hFunnel, hSign, _, _, _⟩ :=
    actual_core_funnel_full_collar_geometry Γ C hInv hc hconv hgeo hB o ho x hx
  exact ⟨γ, hγ, sign, hs, a, ha, hEmb, hFunnel, hSign⟩


omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
/-- The zero section of the signed cyclic radius projects onto the entire
physical geodesic of its original generator. -/
theorem cyclic_funnel_zero_section_trace (γ : Γ)
    (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|) (sign : ℝ) (hs : sign ≠ 0) :
    let Z := Subgroup.zpowers (γ : SL(2, ℝ))
    let r := fun q => sign * actualCyclicRadius Z γ hγ rfl q
    cyclicInclusion Γ γ '' {q | r q = 0} =
      OrbitSurface.projection Γ '' range (hyperbolicAxis γ hγ) := by
  let Z := Subgroup.zpowers (γ : SL(2, ℝ))
  let r := fun q => sign * actualCyclicRadius Z γ hγ rfl q
  have haxis (z : ℍ) :
      r (OrbitSurface.projection Z z) = 0 ↔ z ∈ range (hyperbolicAxis γ hγ) := by
    have hcoord : r (OrbitSurface.projection Z z) = sign * Real.arsinh (coordinates γ hγ z).1 := rfl
    rw [hcoord, mul_eq_zero, Real.arsinh_eq_zero_iff]
    constructor
    · rintro (he | he)
      · exact (hs he).elim
      refine ⟨(coordinates γ hγ z).2, (coordinates γ hγ).injective ?_⟩
      rw [coordinates_hyperbolicAxis, ← he]
    · rintro ⟨t, rfl⟩
      exact Or.inr (by rw [coordinates_hyperbolicAxis])
  change cyclicInclusion Γ γ '' {q | r q = 0} = _
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨z, rfl⟩ := OrbitSurface.projection_surjective Z q
    exact ⟨z, (haxis z).mp hq, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨OrbitSurface.projection Z z, (haxis z).mpr hz, rfl⟩

/-- The closure of the complete physical funnel adds exactly its own
projected wall. Local collars at every true core frontier point exclude
accumulation on other physical walls. -/
theorem actual_core_funnel_closure
    (C : Set ℍ) (hInv : Invariant Γ C) (hc : IsClosed C)
    (hconv : GeodesicallyConvex C) (hgeo : LocallyGeodesicBoundary C)
    (hB : IsCompact (boundary Γ C)) (o : ℍ) (ho : o ∈ interior C)
    (x : ℍ) (hx : x ∉ C) :
    let D := imageDomain Γ C
    let F := connectedComponentIn Dᶜ (OrbitSurface.projection Γ x)
    closure F = F ∪ OrbitSurface.projection Γ ''
      frontier (connectedComponentIn (OrbitSurface.projection Γ ⁻¹' F) x) := by
  let D := imageDomain Γ C
  let P := OrbitSurface.projection Γ
  let F := connectedComponentIn Dᶜ (P x)
  obtain ⟨i, hxi, hi⟩ := exists_root_component_wall C hc hconv hgeo o ho x hx
  change closure F = F ∪ P ''
    frontier (connectedComponentIn (OrbitSurface.projection Γ ⁻¹' F) x)
  rw [actual_exterior_lift_component Γ C hInv x hx, hi, frontier_wallOutside]
  have hFi : P '' wallOutside C o ho i = F :=
    projected_wallOutside_eq_component Γ C hInv hc hconv o ho i x hxi
  refine Subset.antisymm ?_ (union_subset subset_closure ?_)
  · intro p hp
    by_cases hpF : p ∈ F
    · exact Or.inl hpF
    right
    have hpD : p ∈ D := by
      by_contra hn
      exact hpF (WP.V5.Stage1.CylinderArea.closure_connectedComponentIn_inter_subset
        Dᶜ (P x) ⟨hp, hn⟩)
    have hpI : p ∉ interior D := by
      have hSub : F ⊆ (interior D)ᶜ := fun q hq hI =>
        (connectedComponentIn_subset _ _ hq) (interior_subset hI)
      exact closure_minimal hSub isOpen_interior.isClosed_compl hp
    have hpFront : p ∈ frontier D := by
      rw [(imageDomain_closed Γ C hInv hc).frontier_eq]
      exact ⟨hpD, hpI⟩
    obtain ⟨z, rfl⟩ := OrbitSurface.projection_surjective Γ p
    have hz : z ∈ frontier C := by
      rw [← preimage_frontier Γ C hInv]
      exact hpFront
    obtain ⟨Q, hzQ, hQ⟩ := normalized_complete_boundary C hgeo z hz
    let k : BoundaryWall C := ⟨range (conjugateAxis Q), Q, rfl, hQ⟩
    let y := wallOutsidePoint C o ho k
    have hyk : y ∈ wallOutside C o ho k := wallOutsidePoint_mem C o ho k
    have hy : y ∉ C := Set.disjoint_left.mp (wallOutside_disjoint_domain C hconv o ho k) hyk
    let H := connectedComponentIn Dᶜ (P y)
    have hHk : P '' wallOutside C o ho k = H :=
      projected_wallOutside_eq_component Γ C hInv hc hconv o ho k y hyk
    obtain ⟨γ, hγ, sign, hs, a, ha, hEmb, hOuter, hSide, hAxis, _, _⟩ :=
      actual_core_funnel_full_collar_geometry Γ C hInv hc hconv hgeo hB o ho y hy
    let Z := Subgroup.zpowers (γ : SL(2, ℝ))
    let j := cyclicInclusion Γ γ
    let r := fun q => sign * actualCyclicRadius Z γ hγ rfl q
    let U := {q | a < r q}
    have hAxisK : range (hyperbolicAxis γ hγ) = k.val := by
      rw [hAxis, actual_exterior_lift_component Γ C hInv y hy,
        complement_component_eq_wallOutside C hc hconv o ho k y hyk, frontier_wallOutside]
    have hpZ : P z ∈ j '' {q | r q = 0} := by
      rw [cyclic_funnel_zero_section_trace Γ γ hγ sign hs, hAxisK]
      exact mem_image_of_mem P hzQ
    have hpU : P z ∈ j '' U := by
      apply image_mono _ hpZ
      intro q hq
      change r q = 0 at hq
      change a < r q
      rwa [hq]
    have hRange : range (fun q : U => j q.val) = j '' U := by
      rw [show (fun q : U => j q.val) = j ∘ Subtype.val from rfl, range_comp, Subtype.range_val]
    have hUOpen : IsOpen (j '' U) := hRange ▸ hEmb.isOpen_range
    obtain ⟨v, ⟨q, hqU, rfl⟩, hqF⟩ := mem_closure_iff_nhds.mp hp _ (hUOpen.mem_nhds hpU)
    have hqPos : 0 < r q := by
      by_contra hn
      have hqD : j q ∈ D := by
        rcases lt_or_eq_of_le (le_of_not_gt hn) with h | h
        · exact interior_subset ((hSide q hqU).1.mpr h)
        · exact (imageDomain_closed Γ C hInv hc).frontier_subset ((hSide q hqU).2.mpr h)
      exact (connectedComponentIn_subset _ _ hqF) hqD
    have hqH : j q ∈ H := by
      change j '' {q | 0 < r q} = H at hOuter
      rw [← hOuter]
      exact mem_image_of_mem j hqPos
    obtain ⟨u, hu, hu'⟩ := hFi.symm ▸ hqF
    obtain ⟨v, hv, hv'⟩ := hHk.symm ▸ hqH
    have hEq := wall_image_eq_of_exterior_collision Γ C hInv hc hconv hgeo o ho i k
      hu hv (hu'.trans hv'.symm)
    rw [hEq]
    exact mem_image_of_mem P hzQ
  · rintro _ ⟨z, hz, rfl⟩
    rw [← hFi]
    apply image_closure_subset_closure_image (OrbitSurface.continuous_projection Γ)
    exact ⟨z, frontier_subset_closure (frontier_wallOutside C o ho i ▸ hz), rfl⟩

end WP.V5.Local.ConformalWitness.AnchoredHull
