import Papers.WP.Proof.Geometry.ActualCorePrescribedDisk
import Papers.WP.Proof.Geometry.ActualFiniteCuspPushIn
import Papers.WP.Proof.Geometry.ActualCoreSideQuotient
import Papers.WP.Proof.Geometry.ActualCoreAtlasBoundary

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups Topology
open Set Metric Relation _root_.Topology unitInterval
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicModel
open WP.Geometry.HyperbolicCusps WP.Topology.CyclicArcCircle
open WP.Topology.PartialMatchingClassification
open LeanEval.Topology.ClassificationOfSurfaces

namespace WP.Geometry.HyperbolicDirichlet.CoreMatching

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
    (P : ActualIdealIndex Γ o F hD → SL(2, ℝ)) (q : ActualIdealIndex Γ o F hD → ℝ)
    (δ : ℝ) (hq : ∀ i, q i ≠ 0) (hδ : 0 < δ)

variable (hpole : ∀ i : ActualIdealIndex Γ o F hD, orderedDirichletVertex Γ o F hD i =
  kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (P i)) Complex.I)
    (hhigh : ∀ i : ActualIdealIndex Γ o F hD,
      actualIdealStripThreshold Γ hf o F hD i (P i) (hpole i) < actualHorocycleHeight (q i) δ)
    (havoid : ∀ i : ActualIdealIndex Γ o F hD,
      Disjoint (actualClosedCuspCap (P i) (actualHorocycleHeight (q i) δ))
        (actualIdealForbidden Γ o F hD i))
    (hdisj : Pairwise (fun i k : ActualIdealIndex Γ o F hD => Disjoint
      (actualClosedCuspCap (P i) (actualHorocycleHeight (q i) δ))
      (actualClosedCuspCap (P k) (actualHorocycleHeight (q k) δ))))
    (hcut : actualTruncatedCell Γ o δ = dirichletCell Γ o \
      ⋃ i : ActualIdealIndex Γ o F hD,
        {z : ℍ | actualHorocycleHeight (q i) δ < ((P i)⁻¹ • z).im})

variable (γ : ActualIdealIndex Γ o F hD → Γ) (hprim : ∀ i, γ i ∈ primitiveParabolics Γ)
    (hform : ∀ i, HyperbolicMargulis.inFrame (P i) (γ i) =
      HyperbolicModel.Axial.AxisClassification.unipotent (q i) ∨
      HyperbolicMargulis.inFrame (P i) (γ i) =
        -HyperbolicModel.Axial.AxisClassification.unipotent (q i))
    (hδe : δ < 1 / 8)


local notation "M" => coreFiniteSideMatching Γ hf o F hD
local notation "e" => coreBoundaryEnumeration Γ hf o F hD
local notation "n" => Fintype.card (ActualBoundaryPiece Γ o F hD)
local notation "D" => coreMatchingDiskHomeomorph Γ hf o δ hδ F hD P q hq
  hpole hhigh havoid hdisj hcut γ hprim hform hδe
local notation "A" => pairedBoundaryArc Γ hf o F hD P q δ hq hδ
  hpole hhigh havoid hdisj hcut
local notation "R" => actualRestrictedSideStep Γ hf o F hD (deepParabolicTruncation Γ δ)

def coreMatchingKleinHomeomorph : Complex.ClosedUnitDisc ≃ₜ
    actualRestrictedKleinCell Γ o (deepParabolicTruncation Γ δ) F hD :=
  (D).trans (actualRestrictedKleinHomeomorph Γ o (deepParabolicTruncation Γ δ) F hD)

local notation "H" => coreMatchingKleinHomeomorph Γ hf o F hD P q δ hq hδ
  hpole hhigh havoid hdisj hcut γ hprim hform hδe

theorem coreMatchingKleinHomeomorph_coe (x : Complex.ClosedUnitDisc) :
    ((H x).val : ℂ) = klein (D x) := rfl

theorem coreMatchingKleinHomeomorph_arc (j : Fin n) (t : I) :
    ((H ((M).arc j t)).val : ℂ) = klein (A (e j) t) :=
  congrArg klein (coreMatchingDiskHomeomorph_arc Γ hf o δ hδ F hD P q hq
    hpole hhigh havoid hdisj hcut γ hprim hform hδe j t)

/-- Every real matching seam is one ORIGINAL restricted partial side generator. -/
theorem coreMatching_relation_to_step (x y : Complex.ClosedUnitDisc)
    (h : (M).relation x y) : R (H x) (H y) := by
  obtain ⟨j, hj, t, rfl, rfl⟩ := h
  cases he : e j with
  | inr i =>
    exact False.elim (hj ((coreFiniteSideMatching_fixed_iff Γ hf o F hD j).mpr ⟨i, he⟩))
  | inl k =>
    refine ⟨k, ?_, ?_⟩
    · rw [coreMatchingKleinHomeomorph_arc, he, pairedBoundaryArc_side]
      exact (pairedRetainedArc_mem Γ hf o F hD P q δ hq hδ
        hpole hhigh havoid hdisj hcut k t).1
    · rw [coreMatchingKleinHomeomorph_arc, coreMatchingKleinHomeomorph_arc]
      rw [← coreMatching_retained_arc_reverse Γ hf o F hD P q δ hq hδ
        hpole hhigh havoid hdisj hcut j k he t]
      exact (kleinAction_klein _ _).symm

/-- Conversely an original partial generator is precisely a matching seam, including endpoints. -/
theorem coreMatching_step_to_relation
    (x y : actualRestrictedKleinCell Γ o (deepParabolicTruncation Γ δ) F hD)
    (h : R x y) : (M).relation ((H).symm x) ((H).symm y) := by
  obtain ⟨k, hk, hxy⟩ := h
  have hxval : klein (D ((H).symm x)) = (x.val : ℂ) := by
    exact congrArg (fun w : actualRestrictedKleinCell Γ o
      (deepParabolicTruncation Γ δ) F hD => (w.val : ℂ)) ((H).apply_symm_apply x)
  have hmem : (D ((H).symm x)).val ∈ actualRetainedSide Γ o F hD δ k :=
    ⟨by
      change klein (D ((H).symm x)) ∈ actualCyclicEdge Γ o F hD k
      rwa [hxval], (D ((H).symm x)).property⟩
  obtain ⟨t, ht⟩ := (pairedRetainedArc_range Γ hf o F hD P q δ hq hδ
    hpole hhigh havoid hdisj hcut k).symm ▸ hmem
  let j := (e).symm (.inl k)
  have hej : e j = .inl k := (e).apply_symm_apply _
  have hnotfix : (M).mate j ≠ j := by
    intro hf'
    obtain ⟨i, hi⟩ := (coreFiniteSideMatching_fixed_iff Γ hf o F hD j).mp hf'
    rw [hej] at hi
    cases hi
  have hx : (M).arc j t = (H).symm x := by
    apply (D).injective
    apply Subtype.ext
    rw [coreMatchingDiskHomeomorph_arc, hej, pairedBoundaryArc_side]
    exact ht
  have hy : (M).arc ((M).mate j) (unitInterval.symm t) = (H).symm y := by
    apply (H).injective
    rw [(H).apply_symm_apply]
    apply Subtype.ext
    apply Subtype.ext
    rw [coreMatchingKleinHomeomorph_arc,
      ← coreMatching_retained_arc_reverse Γ hf o F hD P q δ hq hδ
        hpole hhigh havoid hdisj hcut j k hej t,
      hej, pairedBoundaryArc_side, ht]
    exact (kleinAction_klein _ _).symm.trans ((congrArg
      (kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ
        (((actualEdgeLabel Γ hf o F hD k)⁻¹ : Γ) : SL(2, ℝ)))) hxval).trans hxy.symm)
  exact ⟨j, hnotfix, t, hx.symm, hy.symm⟩


/-- The genuine whole partial-generator quotient is transported to the standard paired disk. -/
def coreMatchingSideQuotientHomeomorph :
    Quotient (actualRestrictedSideGluingSetoid Γ hf o F hD
      (deepParabolicTruncation Γ δ)) ≃ₜ Quot (M).relation :=
  eqvGenQuotientCongrRawOfGeneratorMaps (H).symm
    (fun x y h => EqvGen.rel _ _
      (coreMatching_step_to_relation Γ hf o F hD P q δ hq hδ
        hpole hhigh havoid hdisj hcut γ hprim hform hδe x y h))
    (fun x y h => EqvGen.rel _ _
      (coreMatching_relation_to_step Γ hf o F hD P q δ hq hδ
        hpole hhigh havoid hdisj hcut γ hprim hform hδe x y h))

/-- Genuine standard-disk pairing quotient to the SAME original deep core. -/
def coreMatchingQuotientHomeomorph : Quot (M).relation ≃ₜ deepParabolicTruncation Γ δ :=
  (coreMatchingSideQuotientHomeomorph Γ hf o F hD P q δ hq hδ
    hpole hhigh havoid hdisj hcut γ hprim hform hδe).symm.trans
      (actualDeepCoreSideGluingHomeomorph Γ hf o F hD δ)

theorem coreMatchingQuotientHomeomorph_mk (x : Complex.ClosedUnitDisc) :
    coreMatchingQuotientHomeomorph Γ hf o F hD P q δ hq hδ
      hpole hhigh havoid hdisj hcut γ hprim hform hδe (Quot.mk (M).relation x) =
        actualDirichletLiftProjection Γ o (deepParabolicTruncation Γ δ) (D x) := by
  let E := coreMatchingSideQuotientHomeomorph Γ hf o F hD P q δ hq hδ
    hpole hhigh havoid hdisj hcut γ hprim hform hδe
  have he : E (Quotient.mk _ (H x)) = Quot.mk (M).relation x := by
    change Quot.mk (M).relation ((H).symm (H x)) = _
    rw [Homeomorph.symm_apply_apply]
  rw [coreMatchingQuotientHomeomorph]
  change actualDeepCoreSideGluingHomeomorph Γ hf o F hD δ
    (E.symm (Quot.mk (M).relation x)) = _
  rw [← he, E.symm_apply_apply]
  apply Subtype.ext
  change OrbitSurface.projection Γ
    ((actualKleinCellHomeomorph Γ o F hD).symm
      (actualKleinCellHomeomorph Γ o F hD ⟨(D x).val, (D x).property.1⟩)).val = _
  rw [Homeomorph.symm_apply_apply]
  rfl

/-- The finite presentation has the same core, by the proved generator realization. -/
def coreMatchingPresentationHomeomorph :
    (M).presentation.PolygonalRealization
      ((M).presentation_valid (coreMatching_side_count_pos Γ hf o F hD)) ≃ₜ
        deepParabolicTruncation Γ δ :=
  ((M).presentationRealizationHomeomorph (coreMatching_side_count_pos Γ hf o F hD)).trans
    (coreMatchingQuotientHomeomorph Γ hf o F hD P q δ hq hδ
      hpole hhigh havoid hdisj hcut γ hprim hform hδe)


include hf hδ hδe hpole hhigh hcut γ hprim hform in
/-- Exact physical frontier: only the genuine horocycle cut arcs project to it.
Surjectivity uses the actual closed Dirichlet projection and the finite cut inequalities. -/
theorem projectedHorocycleCuts_eq_frontier :
    (⋃ i : ActualIdealIndex Γ o F hD,
      OrbitSurface.projection Γ '' range
        (actualBoundaryArc Γ o F hD P q δ hq hδ hf (.inr i))) =
          frontier (deepParabolicTruncation Γ δ) := by
  classical
  let K := deepParabolicTruncation Γ δ
  let Q : dirichletCell Γ o → OrbitSurface Γ := fun z => OrbitSurface.projection Γ z
  let U : Set (dirichletCell Γ o) := ⋃ i : ActualIdealIndex Γ o F hD,
    {z | actualHorocycleHeight (q i) δ < ((P i)⁻¹ • z.val).im}
  have hpre : Q ⁻¹' K = Uᶜ := by
    ext z
    have hz : z.val ∈ actualTruncatedCell Γ o δ ↔ Q z ∈ K :=
      and_iff_right z.property
    change Q z ∈ K ↔ z ∈ Uᶜ
    rw [← hz, hcut]
    simp only [mem_sdiff, mem_iUnion, mem_ofPred_eq, z.property, true_and,
      mem_compl_iff, U]
  have himg : Q '' U = Kᶜ := by
    rw [← show Q ⁻¹' Kᶜ = U by rw [preimage_compl, hpre, compl_compl]]
    exact image_preimage_eq _ (isQuotientMap_dirichlet_projection Γ o).surjective
  have hcl : closure U ⊆ ⋃ i : ActualIdealIndex Γ o F hD,
      {z : dirichletCell Γ o | actualHorocycleHeight (q i) δ ≤ ((P i)⁻¹ • z.val).im} := by
    apply closure_minimal
    · intro z hz
      obtain ⟨i, hi⟩ := mem_iUnion.mp hz
      refine mem_iUnion.mpr ⟨i, ?_⟩
      change actualHorocycleHeight (q i) δ ≤ ((P i)⁻¹ • z.val).im
      exact le_of_lt hi
    · exact isClosed_iUnion_of_finite (fun i => isClosed_le continuous_const
        (UpperHalfPlane.continuous_im.comp
          ((continuous_const_smul (P i)⁻¹).comp continuous_subtype_val)))
  have hsmall : δ < 1 / 4 := hδe.trans (by norm_num)
  ext y
  constructor
  · intro hy
    obtain ⟨i, z, ⟨t, rfl⟩, rfl⟩ := mem_iUnion.mp hy
    let z := actualBoundaryArc Γ o F hD P q δ hq hδ hf (.inr i) t
    have hd : dist z ((γ i : SL(2, ℝ)) • z) = 2 * δ := by
      apply (actualHorocycleHeight_displacement
        (P i) (γ i) (q i) δ (hform i) (hq i) hδ z).mpr
      exact framedHorocycleArc_im _ _ _ _ _ _
    rw [actualCoreFrontier_eq_cuspClass_frontiers Γ hf δ hδ hsmall]
    apply mem_iUnion.mpr
    refine ⟨Quotient.mk (parabolicCuspSetoid Γ) ⟨γ i, hprim i⟩, ?_⟩
    change OrbitSurface.projection Γ z ∈ frontier (cuspRegion Γ δ (γ i))
    rw [frontier_cuspRegion Γ (γ i) (hprim i) (P i) (q i) (hform i) (hq i) δ hδ hsmall,
      range_actualHorocycle Γ (γ i) (P i) (q i) (hform i) (hq i) δ hδ]
    exact ⟨z, hd, rfl⟩
  · intro hy
    have hyK : y ∈ K :=
      (HyperbolicCompactCore.isOpen_parabolicThinPart Γ δ).isClosed_compl.frontier_subset hy
    have hycl : y ∈ closure (Q '' U) := by
      rw [himg]
      rw [frontier_eq_closure_inter_closure] at hy
      exact hy.2
    obtain ⟨z, hz, he⟩ := (isClosedMap_dirichlet_projection Γ o).closure_image_subset U hycl
    change Q z = y at he
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcl hz)
    have hnot : z ∉ U := by
      have hm : z ∈ Q ⁻¹' K := by change Q z ∈ K; rwa [he]
      rwa [hpre] at hm
    have hheight : ((P i)⁻¹ • z.val).im = actualHorocycleHeight (q i) δ := by
      apply le_antisymm _ hi
      exact le_of_not_gt (fun h => hnot (mem_iUnion.mpr ⟨i, h⟩))
    have hzarc : z.val ∈ range (actualBoundaryArc Γ o F hD P q δ hq hδ hf (.inr i)) := by
      change z.val ∈ range (framedHorocycleArc _ _ _ _ _)
      rw [actual_horocycle_cut_arc_range Γ hf o F hD i (P i) (hpole i) _ _ (hhigh i)]
      exact ⟨z.property, hheight⟩
    exact mem_iUnion.mpr ⟨i, z.val, hzarc, he⟩


/-- The actual free-side subset of a genuine partial-matching disk quotient. -/
def matchingFreeBoundary {m : ℕ} (matching : FiniteSideMatching m) :
    Set (Quot matching.relation) :=
  ⋃ j : Fin m, ⋃ (_h : matching.mate j = j), Quot.mk matching.relation '' range (matching.arc j)

theorem coreMatchingQuotientHomeomorph_freeBoundary :
    coreMatchingQuotientHomeomorph Γ hf o F hD P q δ hq hδ
      hpole hhigh havoid hdisj hcut γ hprim hform hδe '' matchingFreeBoundary M =
        Subtype.val ⁻¹' frontier (deepParabolicTruncation Γ δ) := by
  classical
  let E := coreMatchingQuotientHomeomorph Γ hf o F hD P q δ hq hδ
    hpole hhigh havoid hdisj hcut γ hprim hform hδe
  ext p
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨j, hj⟩ := mem_iUnion.mp hw
    obtain ⟨hfix, x, ⟨t, rfl⟩, rfl⟩ := mem_iUnion.mp hj
    obtain ⟨i, hi⟩ := (coreFiniteSideMatching_fixed_iff Γ hf o F hD j).mp hfix
    change (E (Quot.mk (M).relation ((M).arc j t))).val ∈
      frontier (deepParabolicTruncation Γ δ)
    rw [coreMatchingQuotientHomeomorph_mk]
    change OrbitSurface.projection Γ (D ((M).arc j t)).val ∈
      frontier (deepParabolicTruncation Γ δ)
    rw [coreMatchingDiskHomeomorph_arc, hi, pairedBoundaryArc_horocycle,
      ← projectedHorocycleCuts_eq_frontier Γ hf o F hD P q δ hq hδ
        hpole hhigh hcut γ hprim hform hδe]
    exact mem_iUnion.mpr ⟨i, _, ⟨t, rfl⟩, rfl⟩
  · intro hp
    obtain ⟨i, z, ⟨t, rfl⟩, he⟩ := mem_iUnion.mp
      ((projectedHorocycleCuts_eq_frontier Γ hf o F hD P q δ hq hδ
        hpole hhigh hcut γ hprim hform hδe).symm ▸ hp)
    let j := (e).symm (.inr i)
    have hej : e j = .inr i := (e).apply_symm_apply _
    have hfix : (M).mate j = j :=
      (coreFiniteSideMatching_fixed_iff Γ hf o F hD j).mpr ⟨i, hej⟩
    refine ⟨Quot.mk (M).relation ((M).arc j t),
      mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨hfix, _, ⟨t, rfl⟩, rfl⟩⟩, ?_⟩
    apply Subtype.ext
    rw [coreMatchingQuotientHomeomorph_mk]
    change OrbitSurface.projection Γ (D ((M).arc j t)).val = p.val
    rw [coreMatchingDiskHomeomorph_arc, hej, pairedBoundaryArc_horocycle]
    exact he

/-- The SAME fixed-side image is precisely the boundary of the original native atlas. -/
theorem coreMatchingQuotientHomeomorph_atlasBoundary :
    letI := actualCoreHalfPlaneChartedSpace Γ hf o F hD γ P q hprim hq hform hpole
      δ hδ (hδe.trans (by norm_num : (1/8 : ℝ) < 1/4)) hcut
    coreMatchingQuotientHomeomorph Γ hf o F hD P q δ hq hδ
      hpole hhigh havoid hdisj hcut γ hprim hform hδe '' matchingFreeBoundary M =
        (modelWithCornersEuclideanHalfSpace 2).boundary (deepParabolicTruncation Γ δ) := by
  let := actualCoreHalfPlaneChartedSpace Γ hf o F hD γ P q hprim hq hform hpole
    δ hδ (hδe.trans (by norm_num : (1/8 : ℝ) < 1/4)) hcut
  rw [actualCoreHalfPlaneAtlas_boundary Γ hf o F hD γ P q hprim hq hform hpole
    δ hδ (hδe.trans (by norm_num : (1/8 : ℝ) < 1/4)) hcut]
  exact coreMatchingQuotientHomeomorph_freeBoundary Γ hf o F hD P q δ hq hδ
    hpole hhigh havoid hdisj hcut γ hprim hform hδe

include hf in
/-- All geometric data, finite matching and both homeomorphisms are CONSTRUCTED on one
original Γ and one depth. There is no supplied matching, partition or desired homeomorphism. -/
theorem exists_actualCoreFiniteMatching (depthBound : ℝ) (hBound : 0 < depthBound) :
    ∃ (o : ℍ) (F : Finset Γ) (_hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
      (δ : ℝ) (_hδ : 0 < δ), δ < depthBound ∧ δ < 1 / 8 ∧
    ∃ (m : ℕ) (matching : FiniteSideMatching m) (hm : 0 < m)
      (dmap : Complex.ClosedUnitDisc ≃ₜ actualTruncatedCell Γ o δ)
      (E : Quot matching.relation ≃ₜ deepParabolicTruncation Γ δ),
      E '' matchingFreeBoundary matching = Subtype.val ⁻¹' frontier (deepParabolicTruncation Γ δ) ∧
      (∀ x : Complex.ClosedUnitDisc, E (Quot.mk matching.relation x) =
        actualDirichletLiftProjection Γ o (deepParabolicTruncation Γ δ) (dmap x)) ∧
      Nonempty (matching.presentation.PolygonalRealization (matching.presentation_valid hm) ≃ₜ
        deepParabolicTruncation Γ δ) ∧
      Nonempty (OrbitSurface Γ ≃ₜ interior (deepParabolicTruncation Γ δ)) := by
  classical
  obtain ⟨o, ho, F, hD, _⟩ := exists_actual_compact_full_klein_region Γ hf
  obtain ⟨γ, P, q, δ, hδ, hq, hpole, hδB, hδe, hdata, hcut,
    hhigh, havoid, hdisj, _, _⟩ :=
      exists_actual_retained_side_arcs Γ o F hD hf ho depthBound hBound
  have hprim (i) := ((mem_finiteMeetingPrimitiveLifts Γ hf o ho (γ i)).mp (hdata i).1).1
  have hform (i) := (hdata i).2
  refine ⟨o, F, hD, δ, hδ, hδB, hδe,
    Fintype.card (ActualBoundaryPiece Γ o F hD), coreFiniteSideMatching Γ hf o F hD,
    coreMatching_side_count_pos Γ hf o F hD,
    coreMatchingDiskHomeomorph Γ hf o δ hδ F hD P q hq
      hpole hhigh havoid hdisj hcut γ hprim hform hδe,
    coreMatchingQuotientHomeomorph Γ hf o F hD P q δ hq hδ
      hpole hhigh havoid hdisj hcut γ hprim hform hδe, ?_, ?_, ?_, ?_⟩
  · exact coreMatchingQuotientHomeomorph_freeBoundary Γ hf o F hD P q δ hq hδ
      hpole hhigh havoid hdisj hcut γ hprim hform hδe
  · exact coreMatchingQuotientHomeomorph_mk Γ hf o F hD P q δ hq hδ
      hpole hhigh havoid hdisj hcut γ hprim hform hδe
  · exact ⟨coreMatchingPresentationHomeomorph Γ hf o F hD P q δ hq hδ
      hpole hhigh havoid hdisj hcut γ hprim hform hδe⟩
  · exact ⟨PushIn.actualCoreInteriorHomeomorph Γ hf δ hδ
      (hδe.trans (by norm_num : (1/8 : ℝ) < 1/4))⟩

end WP.Geometry.HyperbolicDirichlet.CoreMatching
