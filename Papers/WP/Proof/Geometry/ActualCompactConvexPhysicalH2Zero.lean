import Papers.WP.Proof.Geometry.ActualFrontierSignedCycle
import Papers.WP.Proof.Geometry.ActualConvexBoundaryStabilizers
import Mathlib.Order.Interval.Set.Infinite

set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped UpperHalfPlane MatrixGroups Pointwise Topology
open Set Metric unitInterval _root_.Topology CategoryTheory CategoryTheory.Limits

namespace WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.FiniteHalfspaces WP.Geometry.PlanarFaces
open WP.Topology

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
variable (C : Set ℍ) (o : ℍ) (hInv : Invariant Γ C) (hc : IsClosed C)
variable (hconv : GeodesicallyConvex C) (ho : o ∈ interior C)
variable (hgeo : LocallyGeodesicBoundary C) (hQ : IsCompact (imageDomain Γ C))
variable {ι : Type*} [Finite ι]
local instance instH2ZeroFintype : Fintype ι := Fintype.ofFinite ι
variable (f : ι → ℂ →ᴬ[ℝ] ℝ)
variable (hcompact : IsCompact (affineRegion f))
variable (hmodel : klein '' fundamentalDomain Γ C o = affineRegion f)

include hInv hc hgeo hQ in
lemma exists_boundary_point_not_vertex (hB : (boundary Γ C).Nonempty) :
    ∃ y : Space Γ C, y ∈ boundary Γ C ∧ y ∉ actualVertexValues Γ C o f := by
  classical
  obtain ⟨y, hy⟩ := hB
  obtain ⟨z, _⟩ := (boundaryProjection_openQuotient Γ C hInv hc).surjective ⟨y, hy⟩
  obtain ⟨P, _, hP⟩ := normalized_complete_boundary C hgeo z z.property
  obtain ⟨L, hL, _, e, _⟩ := exists_boundary_circle_homeomorph Γ C hInv hc hgeo hQ P hP
  let : Fact (0 < L) := ⟨hL⟩
  let : Infinite (Ico (0 : ℝ) (0 + L)) := Set.Ico.infinite (by simpa using hL)
  let : Infinite (AddCircle L) := Infinite.of_injective
    (AddCircle.equivIco L 0).symm (AddCircle.equivIco L 0).symm.injective
  have hinj : Function.Injective (fun t : AddCircle L => (e t).val.val) :=
    Subtype.val_injective.comp (Subtype.val_injective.comp e.injective)
  obtain ⟨z, ⟨t, rfl⟩, hz⟩ :=
    (Set.infinite_range_of_injective hinj).exists_notMem_finset (actualVertexValues Γ C o f)
  exact ⟨_, (e t).val.property, hz⟩

include hInv hc hconv ho hgeo hQ hcompact hmodel in
/-- Physical boundary nonemptiness supplies a true physical edge, without an edge input. -/
theorem exists_physicalProjectedFace (hB : (boundary Γ C).Nonempty) :
    (physicalProjectedFaces Γ C o f).Nonempty := by
  classical
  obtain ⟨y, hyB, hyV⟩ := exists_boundary_point_not_vertex Γ C o hInv hc hgeo hQ f hB
  have hsk := physical_boundary_subset_skeleton Γ C o hInv hc hyB
  rw [← actualNativeArcs_cover Γ C o f hcompact hmodel] at hsk
  rcases hsk with hv | hj
  · obtain ⟨v, hv⟩ := hv
    exact (hyV (hv ▸ v.property)).elim
  obtain ⟨j, t, ht⟩ := mem_iUnion.mp hj
  have ht₀ : t ≠ 0 := by
    intro h
    have hv := (actualNativeArc_endpoints Γ C o f hcompact hmodel j).1
    obtain ⟨v, hv⟩ := hv
    exact hyV ((hv.trans ((congrArg (actualNativeArc Γ C o f hcompact hmodel j) h).symm.trans ht))
      ▸ v.property)
  have ht₁ : t ≠ 1 := by
    intro h
    have hv := (actualNativeArc_endpoints Γ C o f hcompact hmodel j).2
    obtain ⟨v, hv⟩ := hv
    exact hyV ((hv.trans ((congrArg (actualNativeArc Γ C o f hcompact hmodel j) h).symm.trans ht))
      ▸ v.property)
  have htopen : 0 < (t : ℝ) ∧ (t : ℝ) < 1 :=
    ⟨lt_of_le_of_ne t.property.1 (fun h => ht₀ (Subtype.ext h.symm)),
      lt_of_le_of_ne t.property.2 (fun h => ht₁ (Subtype.ext h))⟩
  let d := projectedFaceRep Γ C o f j
  let z := nativeFaceArc Γ C o f hcompact hmodel d t
  have hzB : z.val ∈ frontier C := by
    have h := ht.symm ▸ hyB
    change z.val ∈ OrbitSurface.projection Γ ⁻¹' frontier (imageDomain Γ C) at h
    rwa [preimage_frontier Γ C hInv] at h
  have hphys : j.val ⊆ boundary Γ C := by
    rw [← projectedFaceRep_spec Γ C o f j]
    exact (projected_face_physical_iff Γ C o hInv hconv ho hgeo f hcompact hmodel d z
      (nativeFaceArc_open Γ C o f hcompact hmodel d t htopen)).mpr hzB
  exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hphys⟩⟩


local instance instH2ZeroTrueFaceTopology : TopologicalSpace (TrueFace f) := ⊥
local instance instH2ZeroTrueFaceDiscrete : DiscreteTopology (TrueFace f) := ⟨rfl⟩
local instance instH2ZeroProjectedFaceTopology : TopologicalSpace (ProjectedFace Γ C o f) := ⊥
local instance instH2ZeroProjectedFaceDiscrete : DiscreteTopology (ProjectedFace Γ C o f) := ⟨rfl⟩

open WP.Topology.RationalNativeGraph

include hInv hc hconv ho hgeo hQ hcompact hmodel in
/-- The original qK sends the actual full-frontier cycle to a nonzero native H₁ class. -/
theorem frontierProjection_cycle_nonzero (c : ℂ) (hcenter : c ∈ interior (affineRegion f))
    (hB : (boundary Γ C).Nonempty) :
    RationalHomology.map (frontierProjection Γ C o f hcompact hmodel hInv hc) 1
      (actualFrontierCycle Γ C o f hcompact hmodel c hcenter) ≠ 0 := by
  classical
  obtain ⟨j, hj⟩ := exists_physicalProjectedFace Γ C o hInv hc hconv ho hgeo hQ
    f hcompact hmodel hB
  have hphys : j.val ⊆ boundary Γ C := (Finset.mem_filter.mp hj).2
  have hcard : Nat.card {a : TrueFace f // trueFaceProjectionIndex Γ C o f a = j} = 1 := by
    rw [projected_face_fiber_exact_card Γ C o hInv hc hconv ho hgeo f hcompact hmodel j,
      ite_eq_left hphys]
  obtain ⟨p, hp⟩ := Nat.card_eq_one_iff_exists.mp hcard
  let ei := cyclicTrueFaceEquiv f hcompact c hcenter
  let i₀ := ei.symm p.val
  have hunique : ∀ i, trueFaceProjectionIndex Γ C o f (ei i) = j ↔ i = i₀ := by
    intro i
    constructor
    · intro h
      apply ei.injective
      simpa only [i₀, Equiv.apply_symm_apply] using
        congrArg Subtype.val (hp ⟨ei i, h⟩)
    · intro h
      rw [h]
      simpa only [i₀, Equiv.apply_symm_apply] using p.property
  have hcoef := cyclePushforward_single_edge ei (cyclicNativeReverse f hcompact c hcenter)
    (trueFaceProjectionIndex Γ C o f) (frontierReverse Γ C o hInv hc f hcompact hmodel)
    j i₀ hunique
  let ds := upstairsFrontierGraph Γ C o f hcompact hmodel
  let dt := actualBoundaryGraph Γ C o hInv hc f hcompact hmodel
  let x := actualFrontierCycle Γ C o f hcompact hmodel c hcenter
  have hd := normalizedMap_deltaCoordinates ds dt (frontierVertexMap Γ C o f)
    (trueFaceProjectionIndex Γ C o f) (frontierReverse Γ C o hInv hc f hcompact hmodel)
    (frontier_start_compat Γ C o hInv hc f hcompact hmodel)
    (frontier_finish_compat Γ C o hInv hc f hcompact hmodel) x
  change deltaCoordinates dt
    (RationalHomology.map (frontierNormalizedMap Γ C o hInv hc f hcompact hmodel) 1 x) =
    RationalHomology.finitePushforward (TrueFace f × Fin 2) (ProjectedFace Γ C o f × Fin 2)
      (signedDartMap (trueFaceProjectionIndex Γ C o f)
        (frontierReverse Γ C o hInv hc f hcompact hmodel)) (deltaCoordinates ds x) at hd
  change deltaCoordinates dt
    (RationalHomology.map (frontierNormalizedMap Γ C o hInv hc f hcompact hmodel) 1 x) =
    RationalHomology.finitePushforward (TrueFace f × Fin 2) (ProjectedFace Γ C o f × Fin 2)
      (signedDartMap (trueFaceProjectionIndex Γ C o f)
        (frontierReverse Γ C o hInv hc f hcompact hmodel))
      (deltaCoordinates ds (actualFrontierCycle Γ C o f hcompact hmodel c hcenter)) at hd
  rw [actualFrontierCycle_delta] at hd
  intro hz
  have hz' : RationalHomology.map
      (frontierNormalizedMap Γ C o hInv hc f hcompact hmodel) 1 x = 0 := by
    rw [← frontierProjection_homology_eq Γ C o hInv hc f hcompact hmodel]
    exact hz
  rw [hz', map_zero] at hd
  change _ = RationalHomology.finitePushforward (TrueFace f × Fin 2)
    (ProjectedFace Γ C o f × Fin 2)
    (signedDartMap (trueFaceProjectionIndex Γ C o f)
      (frontierReverse Γ C o hInv hc f hcompact hmodel))
    (cycleMorphism ei (cyclicNativeReverse f hcompact c hcenter) 1) at hd
  dsimp only at hcoef
  rw [← hd] at hcoef
  norm_num at hcoef

include hInv hc hconv ho hgeo hQ hcompact hmodel in
lemma frontierProjection_H1_injective (c : ℂ) (hcenter : c ∈ interior (affineRegion f))
    (e : closedBall (0 : Fin 2 → ℝ) 1 ≃ₜ fundamentalDomain Γ C o)
    (hF : ∀ x, (e x).val ∈ frontier (fundamentalDomain Γ C o) ↔ x.val ∈ sphere 0 1)
    (hB : (boundary Γ C).Nonempty) :
    Function.Injective
      (RationalHomology.map (frontierProjection Γ C o f hcompact hmodel hInv hc) 1).hom := by
  apply LinearMap.ker_eq_bot.mp
  apply le_antisymm
  · intro x hx
    change x = 0
    obtain ⟨a, ha⟩ := actualFrontierCycle_spans Γ C o f hcompact hmodel c hcenter e hF x
    have hz : RationalHomology.map
        (frontierProjection Γ C o f hcompact hmodel hInv hc) 1 x = 0 := hx
    rw [← ha, map_smul] at hz
    have ha₀ : a = 0 := (smul_eq_zero.mp hz).resolve_right
      (frontierProjection_cycle_nonzero Γ C o hInv hc hconv ho hgeo hQ
        f hcompact hmodel c hcenter hB)
    rw [← ha, ha₀, zero_smul]
  · exact bot_le

include hInv hc hconv ho hgeo hQ hcompact hmodel in
/-- At this fixed e/χ, the genuine native H₂ kernel vanishes. -/
theorem physicalH2_isZero_at_model (c : ℂ) (hcenter : c ∈ interior (affineRegion f))
    (e : closedBall (0 : Fin 2 → ℝ) 1 ≃ₜ fundamentalDomain Γ C o)
    (hI : ∀ x, (e x).val ∈ interior (fundamentalDomain Γ C o) ↔ x.val ∈ ball 0 1)
    (hF : ∀ x, (e x).val ∈ frontier (fundamentalDomain Γ C o) ↔ x.val ∈ sphere 0 1)
    (hB : (boundary Γ C).Nonempty) : IsZero (RationalHomology.group (Space Γ C) 2) := by
  let d := actualBoundaryGraph Γ C o hInv hc f hcompact hmodel
  let a := liftedAttachment Γ C o hInv hc e hI hF
  have hg := frontierProjection_H1_injective Γ C o hInv hc hconv ho hgeo hQ
    f hcompact hmodel c hcenter e hF hB
  have ha : Function.Injective
      (RationalHomology.map (RationalSingleDisk.attachingBoundary d a) 1).hom := by
    rw [attaching_homology_frontierProjection Γ C o f hcompact hmodel hInv hc e hI hF]
    exact hg.comp
      ((RationalHomology.homotopyEquivIso
        (sphereFrontierHomeomorph Γ C o f hcompact hmodel e hF).toHomotopyEquiv
        1).toLinearEquiv.injective)
  have hs : Function.Injective (RationalSingleDisk.scalarBoundaryOperator d a) :=
    ha.comp RationalSingleDisk.sphereH1Coordinates.symm.toLinearEquiv.injective
  let E := actualSecondKernelEquiv Γ C o hInv hc f hcompact hmodel e hI hF
  apply ModuleCat.isZero_iff_subsingleton.mpr
  refine ⟨fun x y => E.injective ?_⟩
  apply Subtype.ext
  exact hs ((E x).property.trans (E y).property.symm)

include hInv hc hconv ho hgeo hQ in
/-- Normal data supply all maps, the physical edge, and its nonzero signed coefficient. -/
theorem compactConvex_physical_H2_isZero (hB : (boundary Γ C).Nonempty) :
    IsZero (RationalHomology.group (Space Γ C) 2) := by
  obtain ⟨G, P, _, _, f, hmodel, _⟩ :=
    exists_fundamental_affine_region Γ C o hInv hc hconv ho hgeo hQ
  have hcompact : IsCompact (affineRegion f) :=
    hmodel ▸ (fundamentalDomain_compact Γ C o hInv hQ).image continuous_klein
  have hcenter : klein o ∈ interior (affineRegion f) := by
    rw [← hmodel]
    change o ∈ klein ⁻¹' interior (klein '' fundamentalDomain Γ C o)
    rw [preimage_interior_klein_image]
    exact center_interior_fundamentalDomain Γ C o ho
  obtain ⟨e, hI, hF, _⟩ := exists_lifted_absoluteCW_at_model Γ C o hInv hc hconv ho hQ
    f hcompact hmodel
  exact physicalH2_isZero_at_model Γ C o hInv hc hconv ho hgeo hQ
    f hcompact hmodel (klein o) hcenter e hI hF hB

include hInv hc hconv ho hgeo hQ in
theorem compactConvex_physical_H2_finrank (hB : (boundary Γ C).Nonempty) :
    Module.finrank ℚ (RationalHomology.group (Space Γ C) 2) = 0 := by
  have := ModuleCat.subsingleton_of_isZero
    (compactConvex_physical_H2_isZero Γ C o hInv hc hconv ho hgeo hQ hB)
  exact Module.finrank_zero_of_subsingleton

end WP.Geometry.HyperbolicModel.ConvexDomain
