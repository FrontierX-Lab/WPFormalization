import Papers.WP.Proof.Local.ConformalWitness.FiniteCuspCap.ActualDepthDisks
import Papers.WP.Proof.Geometry.CuspClassDeformations

/-! Exact intersections of the actual deep core and its closed cusp disks. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
open Set Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.ConformalWitness.FiniteCuspCap

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.Geometry.HyperbolicMargulis
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Local.ConformalWitness.CuspPuncturedDisk

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (U : Set (OrbitSurface Γ)) (d : ℝ) (hd : 0 < d) (hdFill : d < fillCut)
  (hTail : ∀ c : ParabolicCuspClass Γ, closure (cuspClassRegionAt Γ d c) ⊆ U)

local notation "K" => (oldPoint Γ '' (U ∩ deepParabolicTruncation Γ d))
local notation "F" => (oldPoint Γ '' U ∪ AddedCenters Γ)
local notation:max "diskAt" c:arg => range (unitClosedCenterDisk Γ c (cuspDiskRadius d)
  (cuspDiskRadius_pos d) (cuspDiskRadius_strictMono hd hdFill))

include hd hdFill hTail in
/-- The original filled carrier is the union of the original truncated core
and the disjoint actual closed disks. Each disk meets that core along
exactly its own original horocycle, with the inherited carrier topology. -/
theorem actual_filled_cap_glues_closed_depth_disks :
    F = K ∪ (⋃ c, diskAt c) ∧ Pairwise (fun c e => Disjoint (diskAt c) (diskAt e)) ∧
      ∀ c, K ∩ diskAt c = oldPoint Γ '' frontier (cuspClassRegionAt Γ d c) := by
  classical
  have hD (c : ParabolicCuspClass Γ) :
      diskAt c = oldPoint Γ '' closure (cuspClassRegionAt Γ d c) ∪ {newPoint Γ c} :=
    range_unitClosedCenterDisk_at_depth Γ c d hd hdFill
  have hThin : deepParabolicTruncation Γ d = (⋃ c, cuspClassRegionAt Γ d c)ᶜ := by
    rw [deepParabolicTruncation, parabolicThinPart_eq_cuspClassRegions]
  have hQuarter : d < 1 / 4 := hdFill.trans_le fillCut_small
  have hDis := cuspClassClosedTails_pairwiseDisjoint Γ d hd hQuarter
  refine ⟨?_, ?_, ?_⟩
  · ext p
    constructor
    · rintro (⟨q,hq,rfl⟩ | ⟨c,rfl⟩)
      · by_cases hqDeep : q ∈ deepParabolicTruncation Γ d
        · exact Or.inl ⟨q,⟨hq,hqDeep⟩,rfl⟩
        · right
          rw [hThin, mem_compl_iff, not_not] at hqDeep
          obtain ⟨c,hc⟩ := mem_iUnion.mp hqDeep
          refine mem_iUnion.mpr ⟨c,?_⟩
          rw [hD c]
          exact Or.inl ⟨q,subset_closure hc,rfl⟩
      · right
        refine mem_iUnion.mpr ⟨c,?_⟩
        rw [hD c]
        exact Or.inr rfl
    · rintro (⟨q,hq,rfl⟩ | hp)
      · exact Or.inl ⟨q,hq.1,rfl⟩
      · obtain ⟨c,hc⟩ := mem_iUnion.mp hp
        rw [hD c] at hc
        rcases hc with ⟨q,hq,rfl⟩ | he
        · exact Or.inl ⟨q,hTail c hq,rfl⟩
        · rw [mem_singleton_iff.mp he]
          exact Or.inr ⟨c,rfl⟩
  · intro c e hne
    rw [hD c, hD e]
    apply Set.disjoint_left.mpr
    rintro p (⟨q,hq,rfl⟩ | he)
    · rintro (⟨r,hr,he⟩ | he)
      · exact (Set.disjoint_left.mp (hDis hne)) hq ((Sum.inl.inj he) ▸ hr)
      · cases he
    · rw [mem_singleton_iff.mp he]
      rintro (⟨r,_,he⟩ | he)
      · cases he
      · exact hne (Sum.inr.inj (mem_singleton_iff.mp he))
  · intro c
    rw [hD c]
    ext p
    constructor
    · rintro ⟨⟨q,hq,rfl⟩,⟨r,hr,he⟩ | he⟩
      · have hqr : r = q := Sum.inl.inj he
        subst r
        refine ⟨q,?_,rfl⟩
        rw [(isOpen_cuspClassRegionAt Γ d c).frontier_eq]
        refine ⟨hr,?_⟩
        intro hc
        exact (show q ∉ ⋃ e, cuspClassRegionAt Γ d e by simpa only [hThin, mem_compl_iff] using hq.2)
          (mem_iUnion.mpr ⟨c,hc⟩)
      · cases he
    · rintro ⟨q,hq,rfl⟩
      rw [(isOpen_cuspClassRegionAt Γ d c).frontier_eq] at hq
      refine ⟨⟨q,⟨hTail c hq.1,?_⟩,rfl⟩,Or.inl ⟨q,hq.1,rfl⟩⟩
      rw [hThin]
      intro h
      obtain ⟨e,he⟩ := mem_iUnion.mp h
      by_cases hce : c = e
      · exact hq.2 (hce.symm ▸ he)
      · exact (Set.disjoint_left.mp (hDis hce)) hq.1 (subset_closure he)

include hd hdFill in
/-- The unit circle of the original attached disk maps exactly onto the
actual horocycle where the compact core meets the disk. -/
theorem image_unitClosedCenterDisk_boundary (c : ParabolicCuspClass Γ) :
    unitClosedCenterDisk Γ c (cuspDiskRadius d) (cuspDiskRadius_pos d)
        (cuspDiskRadius_strictMono hd hdFill) '' {v | ‖v.val‖ = 1} =
      oldPoint Γ '' frontier (cuspClassRegionAt Γ d c) := by
  let a := cuspDiskRadius d
  let ha := cuspDiskRadius_pos d
  let haFill := cuspDiskRadius_strictMono hd hdFill
  let s := closedParameterDiskScale a ha
  let f := unitClosedCenterDisk Γ c a ha haFill
  have hScale (v : ClosedParameterDisk 1) : ‖(s v).val‖ = a * ‖v.val‖ := by
    change ‖a • v.val‖ = _
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha]
  have hScaleLt (v : ClosedParameterDisk 1) : ‖(s v).val‖ < a ↔ ‖v.val‖ < 1 := by
    rw [hScale]
    constructor
    · intro h
      exact (mul_lt_mul_iff_of_pos_left ha).mp (by simpa only [mul_one] using h)
    · intro h
      simpa only [mul_one] using mul_lt_mul_of_pos_left h ha
  have hStrict : f '' {v : ClosedParameterDisk 1 | ‖v.val‖ < 1} =
      oldPoint Γ '' cuspClassRegionAt Γ d c ∪ {newPoint Γ c} := by
    rw [← range_classDiskMap Γ d hd]
    ext p
    constructor
    · rintro ⟨v, hv, rfl⟩
      have hvLt := (hScaleLt v).mpr hv
      change centerChart Γ c ⟨(s v).val, (s v).property.trans_lt haFill⟩ ∈ _
      by_cases hv0 : (s v).val = 0
      · exact Or.inr (by simp [centerChart,hv0])
      · left
        let u : PuncturedDisk a := ⟨(s v).val,hv0,hvLt⟩
        let w : PuncturedDisk fillRadius := ⟨(s v).val,hv0,(s v).property.trans_lt haFill⟩
        have hw : centerChart Γ c ⟨(s v).val, (s v).property.trans_lt haFill⟩ =
            oldPoint Γ (classDiskMap Γ fillCut fillCut_pos c w) :=
          centerChart_puncture Γ c w
        rw [hw, classDiskMap_depth_compatible Γ fillCut d fillCut_pos hd c
          (s v).val w.property u.property]
        exact ⟨_,mem_range_self u,rfl⟩
    · rintro (⟨x,⟨u,rfl⟩,rfl⟩ | hp)
      · let v : ClosedParameterDisk a := ⟨u.val,u.property.2.le⟩
        refine ⟨s.symm v,(hScaleLt _).mp ?_,?_⟩
        · rw [s.apply_symm_apply]
          exact u.property.2
        · change centerChart Γ c ⟨(s (s.symm v)).val, (s (s.symm v)).property.trans_lt haFill⟩ =
            oldPoint Γ (classDiskMap Γ d hd c u)
          simp only [s.apply_symm_apply]
          let w : PuncturedDisk fillRadius := ⟨u.val,u.property.1,u.property.2.trans haFill⟩
          rw [show centerChart Γ c ⟨v.val,v.property.trans_lt haFill⟩ =
            oldPoint Γ (classDiskMap Γ fillCut fillCut_pos c w) from centerChart_puncture Γ c w]
          exact congrArg (oldPoint Γ)
            (classDiskMap_depth_compatible Γ fillCut d fillCut_pos hd c u.val w.property u.property)
      · rw [mem_singleton_iff.mp hp]
        let v : ClosedParameterDisk a := ⟨0, by simpa only [norm_zero] using ha.le⟩
        refine ⟨s.symm v, (hScaleLt _).mp ?_,?_⟩
        · rw [s.apply_symm_apply]
          simpa only [v,norm_zero] using ha
        · change centerChart Γ c ⟨(s (s.symm v)).val, (s (s.symm v)).property.trans_lt haFill⟩ =
            newPoint Γ c
          simp [s.apply_symm_apply,v,centerChart]
  have hClosed : range f = oldPoint Γ '' closure (cuspClassRegionAt Γ d c) ∪ {newPoint Γ c} :=
    range_unitClosedCenterDisk_at_depth Γ c d hd hdFill
  have hFInj := (unitClosedCenterDisk_isClosedEmbedding Γ c a ha haFill).injective
  have hBoundary : {v : ClosedParameterDisk 1 | ‖v.val‖ = 1} =
      (univ : Set (ClosedParameterDisk 1)) \ {v | ‖v.val‖ < 1} := by
    ext v
    simp only [mem_ofPred_eq,mem_sdiff,mem_univ,true_and,not_lt]
    exact ⟨fun hv => hv.ge, fun hv => le_antisymm v.property hv⟩
  change f '' _ = _
  rw [hBoundary,image_sdiff hFInj,image_univ,hClosed,hStrict,
    (isOpen_cuspClassRegionAt Γ d c).frontier_eq]
  ext p
  cases p with
  | inl x =>
    simp only [mem_sdiff,mem_union,mem_image,mem_singleton_iff]
    constructor
    · rintro ⟨⟨q,hq,he⟩ | he, hn⟩
      · cases Sum.inl.inj he
        exact ⟨x,⟨hq,fun hx => hn (Or.inl ⟨x,hx,rfl⟩)⟩,rfl⟩
      · cases he
    · rintro ⟨q,hq,he⟩
      cases Sum.inl.inj he
      refine ⟨Or.inl ⟨x,hq.1,rfl⟩,?_⟩
      rintro (⟨r,hr,he⟩ | he)
      · exact hq.2 ((Sum.inl.inj he) ▸ hr)
      · cases he
  | inr e =>
    constructor
    · rintro ⟨⟨q,_,he⟩ | he,hn⟩
      · cases he
      · exact (hn (Or.inr he)).elim
    · rintro ⟨q,_,he⟩
      cases he

end WP.V5.Local.ConformalWitness.FiniteCuspCap
