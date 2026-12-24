import Papers.WP.Proof.Local.GenuineCutModuli.ReferenceCompactEndPermutation
import Papers.WP.Proof.Topology.ActualFiniteCutGlobalCuspPartition

/-! Two original cusps of the same actual cut component can be filled
inside that component while its entire old cut trace stays outside. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

open Set Function Topology Metric
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.Geometry.HyperbolicModel.FiniteCut WP.Geometry.HyperbolicModel.FiniteCut.GlobalFactory
open WP.V5.Local.MarkedReference WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Local.ConformalWitness.FilledComplex WP.V5.Local.ConformalWitness.FiniteCuspCap
open WP.V5.Local.ConformalWitness.CuspPuncturedDisk

/-- Fill precisely the two named original cusp centers in one actual
open component of the original complement. -/
theorem actual_filled_cut_component_two_cusps
    (Δ : Subgroup SL(2,ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
    (F : Finset (Classes.Primitive Δ)) (c d : ParabolicCuspClass Δ)
    (hSame : cuspVertex Δ F c = cuspVertex Δ F d) :
    ∃ U : Set (FilledPoint Δ), IsOpen U ∧ IsPreconnected U ∧
      (∀ b, newPoint Δ b ∈ U ↔ b = c ∨ b = d) ∧
      oldPoint Δ ⁻¹' U ⊆ complement Δ F := by
  let W := componentImage Δ F (cuspVertex Δ F c)
  let A := oldPoint Δ '' W
  let t := min (ambientCuspDepth Δ F) (1/16)
  have ht : 0 < t := lt_min (ambientCuspDepth_pos Δ F) (by norm_num)
  have htF : t < fillCut := (min_le_right _ _).trans_lt (by norm_num [fillCut])
  have htQ : t ≤ (1/4 : ℝ) := (min_le_right _ _).trans (by norm_num)
  have hW : IsPreconnected W := isPreconnected_connectedComponentIn.image _
    (OrbitSurface.continuous_projection Δ).continuousOn
  have hA : IsPreconnected A := hW.image _ (continuous_oldPoint Δ).continuousOn
  have hAOpen : IsOpen A := (oldPoint_isOpenMap Δ) _ (componentImage_open Δ F _)
  let V (b : ParabolicCuspClass Δ) :=
    (centerFilledChart Δ b).symm '' ball (0 : ℂ) (cuspDiskRadius t)
  have hVRead (b : ParabolicCuspClass Δ) :
      V b = oldPoint Δ '' cuspClassRegionAt Δ t b ∪ {newPoint Δ b} :=
    reference_filledEndChart_image_ball Δ b t ht htF
  have hVSource (b : ParabolicCuspClass Δ) :
      ball (0 : ℂ) (cuspDiskRadius t) ⊆ (centerFilledChart Δ b).symm.source := by
    rw [OpenPartialHomeomorph.symm_source,centerFilledChart,OpenPartialHomeomorph.trans_target,
      diskInclusionPartial_target]
    have hE : (centerInclusionPartial Δ b).symm.target = univ := by
      rw [OpenPartialHomeomorph.symm_target,centerInclusionPartial_source]
    rw [hE,preimage_univ,inter_univ]
    intro z hz
    exact (mem_ball_zero_iff.mp hz).trans (cuspDiskRadius_strictMono ht htF)
  have hVOpen (b : ParabolicCuspClass Δ) : IsOpen (V b) :=
    (centerFilledChart Δ b).symm.isOpen_image_of_subset_source isOpen_ball (hVSource b)
  have hVConn (b : ParabolicCuspClass Δ) : IsPreconnected (V b) :=
    (convex_ball _ _).isPreconnected.image _
      ((centerFilledChart Δ b).symm.continuousOn.mono (hVSource b))
  have hTail (b : ParabolicCuspClass Δ) (hb : cuspVertex Δ F b = cuspVertex Δ F c) :
      cuspClassRegionAt Δ t b ⊆ W := by
    change cuspClassRegionAt Δ t b ⊆ componentImage Δ F (cuspVertex Δ F c)
    rw [←hb]
    apply Subset.trans _ (ambient_cusp_in_vertex Δ F b)
    rw [cuspClassRegionAt_representative,cuspClassRegionAt_representative]
    rintro _ ⟨x,hx,rfl⟩
    refine ⟨x,?_,rfl⟩
    change dist x ((cuspClassPrimitive Δ b).val • x) < 2*t at hx
    change dist x ((cuspClassPrimitive Δ b).val • x) < 2*ambientCuspDepth Δ F
    exact hx.trans_le (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num))
  have hMeet (b : ParabolicCuspClass Δ) (hb : cuspVertex Δ F b = cuspVertex Δ F c) :
      (A ∩ V b).Nonempty := by
    obtain ⟨p,hp⟩ := cuspRegion_nonempty Δ t ht htQ _ (cuspClassPrimitive Δ b).property
    have hp' : p ∈ cuspClassRegionAt Δ t b := by rwa [cuspClassRegionAt_representative]
    exact ⟨oldPoint Δ p,⟨p,hTail b hb hp',rfl⟩,
      hVRead b ▸ Or.inl ⟨p,hp',rfl⟩⟩
  let U := (A ∪ V c) ∪ V d
  have hURead : U = A ∪ {newPoint Δ c,newPoint Δ d} := by
    ext p
    simp only [U,mem_union,hVRead,mem_insert_iff,mem_singleton_iff]
    constructor
    · rintro ((hp | (⟨q,hq,rfl⟩ | hc)) | (⟨q,hq,rfl⟩ | hd))
      · exact Or.inl hp
      · exact Or.inl ⟨q,hTail c rfl hq,rfl⟩
      · exact Or.inr (Or.inl hc)
      · exact Or.inl ⟨q,hTail d hSame.symm hq,rfl⟩
      · exact Or.inr (Or.inr hd)
    · rintro (h | h | h)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr (Or.inr h))
      · exact Or.inr (Or.inr h)
  refine ⟨U,(hAOpen.union (hVOpen c)).union (hVOpen d),?_,?_,?_⟩
  · have hFirst := IsPreconnected.union' (hMeet c rfl) hA (hVConn c)
    have hInt : ((A ∪ V c) ∩ V d).Nonempty := (hMeet d hSame.symm).mono
      (inter_subset_inter_left _ subset_union_left)
    exact IsPreconnected.union' hInt hFirst (hVConn d)
  · intro b
    rw [hURead,mem_union,mem_insert_iff,mem_singleton_iff]
    constructor
    · rintro (⟨p,_,h⟩ | h | h)
      · change Sum.inl p = Sum.inr b at h
        cases h
      · exact Or.inl (Sum.inr_injective h)
      · exact Or.inr (Sum.inr_injective h)
    · rintro (rfl | rfl)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
  · intro p hp
    change oldPoint Δ p ∈ U at hp
    rw [hURead] at hp
    rcases hp with ⟨q,hq,he⟩ | h
    · exact ambient_image_subset Δ F _ ((Sum.inl_injective he) ▸ hq)
    · rcases h with h | h
      · change Sum.inl p = Sum.inr c at h
        cases h
      · change Sum.inl p = Sum.inr d at h
        cases h

#print axioms actual_filled_cut_component_two_cusps

end WP.V5.BoundaryRelabelProposal
