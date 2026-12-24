import Papers.WP.Proof.Geometry.CarrierMonodromy.SubgroupCover
import Papers.WP.Proof.Geometry.ActualCyclicFaceFrontier.InclusionCharts

/-! The actual monodromy lift of a compact region preserves its ambient
interior and frontier on the genuine complete subgroup cover. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

universe u
open Set Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.CarrierMonodromy

open WP.External.HyperbolicPacking WP.Geometry.HyperbolicModel
open WP.V5.Local WP.V5.Local.Joint

variable (S : QuotientSurface.{u}) (hc : S.domain = univ)
  (l : SL2Lift (sourceDeck S)) (K : Set S.Point) (z : ℍ) (hz : S.project z ∈ K)

local instance compactRegionLiftDiscrete : DiscreteTopology l.group := CoherentLift.source_lift_discrete S l
local instance compactRegionLiftFree : IsCancelSMul l.group ℍ := CoherentLift.source_lift_free S l

local notation "L" => carrierSubgroup S hc l K z hz
local notation "H" => carrierSubgroup_le S hc l K z hz
local notation "Q" => OrbitSurface L

local instance compactRegionSubgroupDiscrete : DiscreteTopology L := SubgroupLoops.discrete_of_le L l.group H
local instance compactRegionSubgroupFree : IsCancelSMul L ℍ := SubgroupLoops.free_of_le L l.group H

/-- Lift the same compact neighborhood and keep its actual interior and
frontier. The lifted region still surjects on the fundamental group of its
own complete monodromy cover. -/
theorem carrier_lift_regular_compact_region [PathConnectedSpace K] [LocallyPathConnectedSpace K]
    (hK : IsCompact K) (hReg : closure (interior K) = K) :
    ∃ (V : Set Q) (e : K ≃ₜ V),
      (SubgroupLoops.inclusion L l.group H).comp
        (⟨fun p => (e p).val,continuous_subtype_val.comp e.continuous⟩ : C(K,Q)) =
        carrierMap S hc l K ∧
      (e ⟨S.project z,hz⟩).val = OrbitSurface.projection L z ∧
      IsCompact V ∧ closure (interior V) = V ∧
      (∀ p : K, p.val ∈ interior K ↔ (e p).val ∈ interior V) ∧
      (∀ p : K, p.val ∈ frontier K ↔ (e p).val ∈ frontier V) ∧
      Function.Surjective (FundamentalGroup.map
        (⟨Subtype.val,continuous_subtype_val⟩ : C(V,Q)) (e ⟨S.project z,hz⟩)) := by
  obtain ⟨f,hBase,hFactor,hEmbedding,hPi⟩ := carrier_lift_to_own_subgroup S hc l K z hz
  let V := range f
  let q := SubgroupLoops.inclusion L l.group H
  let E := CoherentLift.sourceIsometry S hc l
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let e : K ≃ₜ V := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (fun x => ⟨f x,mem_range_self x⟩)
      ⟨fun x y h => hEmbedding.injective (congrArg Subtype.val h),
        fun ⟨_,x,hx⟩ => ⟨x,Subtype.ext hx⟩⟩)
    (f.continuous.subtype_mk _)
  have he (x : K) : (e x).val = f x := rfl
  have hq := WP.V5.Stage1.CyclicFrontier.inclusion_isLocalHomeomorph L l.group H
  have hProj (x : K) : q (f x) = E.symm x.val := ContinuousMap.congr_fun hFactor x
  have hRange : q '' V = E.symm '' K := by
    ext y
    constructor
    · rintro ⟨_,⟨x,rfl⟩,rfl⟩
      exact ⟨x,x.property,(hProj x).symm⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨f ⟨x,hx⟩,mem_range_self _,hProj ⟨x,hx⟩⟩
  let j : interior K → K := Set.inclusion interior_subset
  have hJ : Continuous j := continuous_inclusion interior_subset
  have hComp : q ∘ (f ∘ j) = E.symm ∘ (Subtype.val : interior K → S.Point) :=
    funext (fun x => hProj (j x))
  have hLoc : IsLocalHomeomorph (f ∘ j) := IsLocalHomeomorph.of_comp
    (hComp.symm ▸ (E.symm.toHomeomorph.isOpenEmbedding.comp
      isOpen_interior.isOpenEmbedding_subtypeVal).isLocalHomeomorph) hq (f.continuous.comp hJ)
  have hI (x : K) : x.val ∈ interior K ↔ (e x).val ∈ interior V := by
    constructor
    · intro hx
      have hO : IsOpen (range (f ∘ j)) := by
        rw [← image_univ]
        exact hLoc.isOpenMap _ isOpen_univ
      exact interior_maximal (range_comp_subset_range _ _) hO ⟨⟨x,hx⟩,rfl⟩
    · intro hx
      have hqInt := hq.isOpenMap.image_interior_subset V ⟨(e x).val,hx,rfl⟩
      rw [hRange,he,hProj] at hqInt
      have hh := E.symm.toHomeomorph.preimage_interior (E.symm '' K)
      change x.val ∈ E.symm.toHomeomorph ⁻¹' interior (E.symm '' K) at hqInt
      rw [hh] at hqInt
      change x.val ∈ interior (E.symm.toHomeomorph ⁻¹' (E.symm.toHomeomorph '' K)) at hqInt
      rwa [preimage_image_eq _ E.symm.toHomeomorph.injective] at hqInt
  have hV : IsCompact V := isCompact_range f.continuous
  have hClose : closure (interior V) = V := by
    apply Subset.antisymm (closure_minimal interior_subset hV.isClosed)
    rintro _ ⟨x,rfl⟩
    have hx : x ∈ closure ((Subtype.val : K → S.Point) ⁻¹' interior K) := by
      have hi : interior K ⊆ range (Subtype.val : K → S.Point) :=
        fun y hy => ⟨⟨y,interior_subset hy⟩,rfl⟩
      rw [closure_subtype,image_preimage_eq_of_subset hi,hReg]
      exact x.property
    apply (image_closure_subset_closure_image f.continuous).trans (closure_mono ?_) ⟨x,hx,rfl⟩
    rintro _ ⟨w,hw,rfl⟩
    exact (hI w).mp hw
  refine ⟨V,e,?_,hBase,hV,hClose,hI,?_,?_⟩
  · apply ContinuousMap.ext
    exact hProj
  · intro x
    rw [frontier,frontier,hK.isClosed.closure_eq,hV.isClosed.closure_eq]
    simp only [mem_sdiff,x.property,(e x).property,true_and,not_congr (hI x)]
  · let i : C(V,Q) := ⟨Subtype.val,continuous_subtype_val⟩
    let g : C(K,V) := ⟨e,e.continuous⟩
    let x : K := ⟨S.project z,hz⟩
    have hf : i.comp g = f := rfl
    have hs := (CorePI1.pi1_mapOfEq_surjective_iff f hBase).mp hPi
    rw [← hf, CorePI1.pi1_map_comp] at hs
    intro γ
    obtain ⟨δ,hδ⟩ := hs γ
    exact ⟨FundamentalGroup.map g x δ,hδ⟩

end WP.V5.Stage1.CarrierMonodromy
