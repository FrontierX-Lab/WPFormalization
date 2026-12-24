import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualFourCuspOuterSwap
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualFilledChamberCuspPair

/-! The finite model marks on the same old shore read the same actual
vertex of the original cut, including its distinguished fourth end. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000

open Set Function Topology Metric
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.Geometry.HyperbolicModel.FiniteCut WP.Geometry.HyperbolicModel.FiniteCut.GlobalFactory
open WP.V5.Local.BorderedSource WP.V5.Local.MarkedReference
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Local.ConformalWitness.CuspPuncturedDisk WP.V5.Local.ConformalWitness.FiniteCuspCap
open WP.Topology.SurfaceMarkedPointMotion
open LeanEval.Topology.ClassificationOfSurfaces (SphereRepresentative)

private theorem original_cusp_tail_meets_filled_neighborhood
    (Δ : Subgroup SL(2,ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
    (c : ParabolicCuspClass Δ) (δ : ℝ) (hδ : 0 < δ)
    (U : Set (FilledPoint Δ)) (hU : IsOpen U) (hc : newPoint Δ c ∈ U) :
    ∃ p ∈ cuspClassRegionAt Δ δ c, oldPoint Δ p ∈ U := by
  let t := min δ (1/16)
  have ht : 0 < t := lt_min hδ (by norm_num)
  have htF : t < fillCut := (min_le_right _ _).trans_lt (by norm_num [fillCut])
  let P := (centerFilledChart Δ c).symm
  let V := P '' ball (0 : ℂ) (cuspDiskRadius t)
  have hV : V = oldPoint Δ '' cuspClassRegionAt Δ t c ∪ {newPoint Δ c} :=
    reference_filledEndChart_image_ball Δ c t ht htF
  have hS : ball (0 : ℂ) (cuspDiskRadius t) ⊆ P.source := by
    rw [show P.source = (centerFilledChart Δ c).symm.source from rfl,
      OpenPartialHomeomorph.symm_source,centerFilledChart,OpenPartialHomeomorph.trans_target,
      diskInclusionPartial_target]
    have he : (centerInclusionPartial Δ c).symm.target = univ := by
      rw [OpenPartialHomeomorph.symm_target,centerInclusionPartial_source]
    rw [he,preimage_univ,inter_univ]
    intro z hz
    exact (mem_ball_zero_iff.mp hz).trans (cuspDiskRadius_strictMono ht htF)
  have hOpen : IsOpen V := P.isOpen_image_of_subset_source isOpen_ball hS
  have hCenter : newPoint Δ c ∈ U ∩ V := ⟨hc,hV ▸ Or.inr rfl⟩
  obtain ⟨x,hx,hOld⟩ := (denseRange_oldPoint Δ).inter_open_nonempty (U ∩ V)
    (hU.inter hOpen) ⟨newPoint Δ c,hCenter⟩
  obtain ⟨p,rfl⟩ := hOld
  rw [hV] at hx
  rcases hx.2 with ⟨z,hz,he⟩ | he
  · have hp : p ∈ cuspClassRegionAt Δ t c := (Sum.inl_injective he) ▸ hz
    refine ⟨p,?_,hx.1⟩
    rw [cuspClassRegionAt_representative] at hp ⊢
    obtain ⟨w,hw,rfl⟩ := hp
    refine ⟨w,?_,rfl⟩
    change dist w ((cuspClassPrimitive Δ c).val • w) < 2*t at hw
    change dist w ((cuspClassPrimitive Δ c).val • w) < 2*δ
    exact hw.trans_le (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num))
  · change Sum.inl p = Sum.inr c at he
    cases he

/-- An actual connected old model region avoiding the old cuff reads
a single original cut vertex for all filled original centers lying in it. -/
theorem actual_four_cusp_region_reads_same_vertex
    (Δ : Subgroup SL(2,ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
    (F : Finset (Classes.Primitive Δ)) (B : OrbitSurface Δ ≃ₜ fourPuncturePlane)
    (E : FilledPoint Δ ≃ₜ SphereRepresentative) (U : Set SphereRepresentative) (hU : IsOpen U)
    (Ω : Set ℂ) (hO : IsOpen Ω) (hConn : IsPreconnected Ω)
    (hRead : ∀ y, E (oldPoint Δ y) ∈ U ↔ (B y).val ∈ Ω)
    (hAvoid : ((Subtype.val ∘ B) '' cutTrace Δ F) ∩ Ω = ∅)
    (c d : ParabolicCuspClass Δ) (hc : E (newPoint Δ c) ∈ U) (hd : E (newPoint Δ d) ∈ U) :
    cuspVertex Δ F c = cuspVertex Δ F d := by
  let W := (Subtype.val ∘ B) ⁻¹' Ω
  have hInj := fourPuncturePlane_isOpen.isOpenEmbedding_subtypeVal.comp B.isOpenEmbedding
  have hW : IsPreconnected W := by
    apply hInj.isInducing.isPreconnected_image.mp
    have hRange : range (Subtype.val ∘ B) = fourPuncturePlane := by
      rw [B.surjective.range_comp]
      exact Subtype.range_coe
    rw [image_preimage_eq_inter_range,hRange,←finite_marked_complement]
    exact preconnected_open_diff_finite Ω hO hConn _ (finite_range _)
  have hSub : W ⊆ complement Δ F := by
    intro p hp hP
    have hM : (B p).val ∈ ((Subtype.val ∘ B) '' cutTrace Δ F) ∩ Ω :=
      ⟨mem_image_of_mem _ hP,hp⟩
    exact notMem_empty _ (hAvoid ▸ hM)
  obtain ⟨p,hp,hUₚ⟩ := original_cusp_tail_meets_filled_neighborhood Δ c
    (ambientCuspDepth Δ F) (ambientCuspDepth_pos Δ F) (E ⁻¹' U) (hU.preimage E.continuous) hc
  obtain ⟨q,hq,hUq⟩ := original_cusp_tail_meets_filled_neighborhood Δ d
    (ambientCuspDepth Δ F) (ambientCuspDepth_pos Δ F) (E ⁻¹' U) (hU.preimage E.continuous) hd
  have hpW : p ∈ W := (hRead _).mp hUₚ
  have hqW : q ∈ W := (hRead _).mp hUq
  let J : complement Δ F → OrbitSurface Δ := Subtype.val
  have hConn' : IsPreconnected (J ⁻¹' W) := by
    apply IsInducing.subtypeVal.isPreconnected_image.mp
    rw [Subtype.image_preimage_coe,inter_eq_right.mpr hSub]
    exact hW
  let p' : complement Δ F := ⟨p,hSub hpW⟩
  let q' : complement Δ F := ⟨q,hSub hqW⟩
  have hpV : ConnectedComponents.mk p' = cuspVertex Δ F c :=
    (componentImage_iff Δ F _ p').mp (ambient_cusp_in_vertex Δ F c hp)
  have hqV : ConnectedComponents.mk q' = cuspVertex Δ F d :=
    (componentImage_iff Δ F _ q').mp (ambient_cusp_in_vertex Δ F d hq)
  have heq : ConnectedComponents.mk p' = ConnectedComponents.mk q' :=
    (ConnectedComponents.coe_eq_coe'.mpr (hConn'.subset_connectedComponent
      (show p' ∈ J ⁻¹' W from hpW) (show q' ∈ J ⁻¹' W from hqW))).symm
  exact hpV.symm.trans (heq.trans hqV)

private theorem preconnected_complex_exterior_unit :
    IsPreconnected ((closedBall (0 : ℂ) 1)ᶜ) := by
  have hSet : (closedBall (0 : ℂ) 1)ᶜ = Inv.inv '' (ball (0 : ℂ) 1 \ {0}) := by
    ext z
    simp only [mem_compl_iff,mem_closedBall_zero_iff,not_le]
    constructor
    · intro hz
      have hp : 0 < ‖z‖ := zero_lt_one.trans hz
      have hn : z ≠ 0 := norm_pos_iff.mp hp
      refine ⟨z⁻¹,⟨mem_ball_zero_iff.mpr ?_,inv_ne_zero hn⟩,inv_inv z⟩
      rw [norm_inv]
      exact (inv_lt_one₀ hp).mpr hz
    · rintro ⟨w,hw,rfl⟩
      rw [norm_inv]
      exact (one_lt_inv₀ (norm_pos_iff.mpr hw.2)).mpr (mem_ball_zero_iff.mp hw.1)
  rw [hSet]
  exact (WP.Topology.PlanarMarkedPointMotion.isPreconnected_ball_diff_singleton
    (0 : ℂ) 1 zero_lt_one).image _ (continuousOn_inv₀.mono (sdiff_subset_compl _ _))

/-- In the actual bound used for the replacement, the old finite
markers 0 and 1 share a vertex and the other two original ends share
the other vertex. -/
theorem actual_four_cusp_standard_marks_read_old_shores
    (Δ : Subgroup SL(2,ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
    (F : Finset (Classes.Primitive Δ)) (B : OrbitSurface Δ ≃ₜ fourPuncturePlane)
    (hOldTrace : (Subtype.val ∘ B) '' cutTrace Δ F = leftFourPunctureCircle)
    (E : FilledPoint Δ ≃ₜ SphereRepresentative) (q : SphereRepresentative)
    (e : Fin 4 → ParabolicCuspClass Δ)
    (hRead : ∀ y, E (oldPoint Δ y) = ((sphereComplementPlane q).symm (B y).val).val)
    (hMarks : ∀ i : Fin 3, E (newPoint Δ (e i.castSucc)) =
      ((sphereComplementPlane q).symm (fourPunctureFiniteMark i)).val)
    (hLast : E (newPoint Δ (e (Fin.last 3))) = q) :
    cuspVertex Δ F (e 0) = cuspVertex Δ F (e 1) ∧
    cuspVertex Δ F (e 2) = cuspVertex Δ F (e 3) := by
  let A := leftCircleCoordinates
  let Q := sphereComplementPlane q
  let m (z : ℂ) : SphereRepresentative := (Q.symm z).val
  have hM : IsOpenEmbedding m := isOpen_compl_singleton.isOpenEmbedding_subtypeVal.comp Q.symm.isOpenEmbedding
  let L := A '' ball (0 : ℂ) 1
  let K := A '' closedBall (0 : ℂ) 1
  have hL : IsOpen L := A.isOpenMap _ isOpen_ball
  have hLConn : IsPreconnected L := (convex_ball _ _).isPreconnected.image _ A.continuous.continuousOn
  have hK : IsCompact K := (isCompact_closedBall _ _).image A.continuous
  have hKConn : IsPreconnected Kᶜ := by
    rw [←A.image_compl]
    exact preconnected_complex_exterior_unit.image _ A.continuous.continuousOn
  have hLeftDis : ((Subtype.val ∘ B) '' cutTrace Δ F) ∩ L = ∅ := by
    rw [hOldTrace,←left_circle_eq_image]
    apply eq_empty_iff_forall_notMem.mpr
    rintro z ⟨⟨u,hu,rfl⟩,⟨v,hv,he⟩⟩
    have huv := A.injective he
    subst v
    exact (mem_ball_zero_iff.mp hv).ne (mem_sphere_zero_iff_norm.mp hu)
  have hRightDis : ((Subtype.val ∘ B) '' cutTrace Δ F) ∩ Kᶜ = ∅ := by
    rw [hOldTrace,←left_circle_eq_image]
    apply eq_empty_iff_forall_notMem.mpr
    rintro z ⟨⟨u,hu,rfl⟩,hz⟩
    exact hz ⟨u,sphere_subset_closedBall hu,rfl⟩
  have hReadIn (y : OrbitSurface Δ) : E (oldPoint Δ y) ∈ m '' L ↔ (B y).val ∈ L := by
    rw [hRead]
    exact hM.injective.mem_set_image
  have hReadOut (y : OrbitSurface Δ) : E (oldPoint Δ y) ∈ (m '' K)ᶜ ↔ (B y).val ∈ Kᶜ := by
    rw [hRead]
    exact not_congr hM.injective.mem_set_image
  have hBelow (i : Fin 3) (hi : i ≠ 2) : fourPunctureFiniteMark i ∈ L := by
    refine ⟨A.symm (fourPunctureFiniteMark i),mem_ball_zero_iff.mpr ?_,A.apply_symm_apply _⟩
    change ‖leftCircleCoordinates.symm (fourPunctureFiniteMark i)‖ < 1
    rw [leftCoordinates_mark,ite_eq_right hi]
    norm_num
  have hAbove : fourPunctureFiniteMark (2 : Fin 3) ∉ K := by
    rintro ⟨v,hv,h⟩
    have he : A.symm (fourPunctureFiniteMark 2) = v := by
      rw [←h,A.symm_apply_apply]
    have hz := mem_closedBall_zero_iff.mp hv
    rw [←he] at hz
    change ‖leftCircleCoordinates.symm (fourPunctureFiniteMark 2)‖ ≤ 1 at hz
    norm_num [leftCoordinates_mark] at hz
  have hLastOut : E (newPoint Δ (e (Fin.last 3))) ∈ (m '' K)ᶜ := by
    rw [hLast]
    rintro ⟨z,_,hz⟩
    exact (Q.symm z).property hz
  have h₂ : E (newPoint Δ (e (2 : Fin 3).castSucc)) ∈ (m '' K)ᶜ := by
    rw [hMarks]
    exact (not_congr (hM.injective.mem_set_image (a := fourPunctureFiniteMark 2))).mpr hAbove
  exact ⟨actual_four_cusp_region_reads_same_vertex Δ F B E (m '' L) (hM.isOpenMap _ hL)
      L hL hLConn hReadIn hLeftDis _ _
      (hMarks (0 : Fin 3) ▸ mem_image_of_mem m (hBelow 0 (by decide)))
      (hMarks (1 : Fin 3) ▸ mem_image_of_mem m (hBelow 1 (by decide))),
    actual_four_cusp_region_reads_same_vertex Δ F B E ((m '' K)ᶜ)
      ((hK.image hM.continuous).isClosed.isOpen_compl) Kᶜ hK.isClosed.isOpen_compl
      hKConn hReadOut hRightDis _ _ h₂ hLastOut⟩

#print axioms actual_four_cusp_region_reads_same_vertex
#print axioms actual_four_cusp_standard_marks_read_old_shores

end WP.V5.BoundaryRelabelProposal
