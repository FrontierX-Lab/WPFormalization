import Papers.WP.Proof.AlgebraicGeometry.UniversalNodeSurvivingBranchPuncture
import Papers.WP.Proof.AlgebraicGeometry.ActualCanonicalNodalComparisonFieldChange

/-! The genuine standard marked node has its two actual attachments and nonzero interior. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2100000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open WP.Geometry WP.Geometry.NodeAlgebra WP.Geometry.ProjectiveNodeComponents WP.Geometry.ProjectiveLineSpecialPoints
open WP.AlgebraicGeometry.UniversalSmoothing WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion

namespace WP.AlgebraicGeometry.MarkedCurves

variable (K : Type) [Field K]

private abbrev k₀ := IsLocalRing.closedPoint K
private abbrev c₀ := contraction (0 : K) 0
private abbrev n₀ := originalZeroNodePoint K (k₀ K)

private theorem standardMarkedPoint_coordinate (u w : K) (b : Bool) :
    originalMark u w (branchCoordinate (u * w) b) = if b then w else u := by
  cases b
  · exact Polynomial.aevalAeval_X _ _
  · exact Polynomial.aevalAeval_Y _ _

/-- In the actual standard chart, any nonzero coefficient puts the original
mark in the unchanged punctured open. -/
theorem standardOriginalMark_mem_punctured (u w : K) (h : u ≠ 0 ∨ w ≠ 0) :
    (Spec.map (CommRingCat.ofHom (originalMark u w).toRingHom)) (k₀ K) ∈
      originalNodePuncturedOpen u w := by
  rw [mem_originalNodePuncturedOpen_iff]
  have hk : (k₀ K).asIdeal = ⊥ := Ideal.eq_bot_of_prime _
  rcases h with h | h
  · left
    change originalMark u w (branchCoordinate (u * w) false) ∉ (k₀ K).asIdeal
    rw [hk, standardMarkedPoint_coordinate K, Ideal.mem_bot]
    exact h
  · right
    change originalMark u w (branchCoordinate (u * w) true) ∉ (k₀ K).asIdeal
    rw [hk, standardMarkedPoint_coordinate K, Ideal.mem_bot]
    exact h

private theorem standardOrigin_not_mem_punctured : n₀ K ∉ originalNodePuncturedOpen (0 : K) 0 := by
  rw [mem_originalNodePuncturedOpen_iff]
  have hk : (k₀ K).asIdeal = ⊥ := Ideal.eq_bot_of_prime _
  change ¬ (originalMark (0 : K) 0 (branchCoordinate ((0 : K) * 0) false) ∉ (k₀ K).asIdeal ∨
    originalMark (0 : K) 0 (branchCoordinate ((0 : K) * 0) true) ∉ (k₀ K).asIdeal)
  simp [hk, standardMarkedPoint_coordinate]

/-- The original surviving branch really meets the closure of the punctured
standard zero-parameter expansion at its actual attachment point. -/
theorem expandedZeroSurvivingBranch_mem_closure_punctured (b : Bool)
    (x : Spec (CommRingCat.of (Polynomial K))) :
    expandedZeroSurvivingBranch K b x ∈ closure (c₀ K ⁻¹' ({n₀ K} : Set _)ᶜ) := by
  let L := Spec (CommRingCat.of (Polynomial K))
  let U : L.Opens := PrimeSpectrum.basicOpen (Polynomial.X : Polynomial K)
  let j := expandedZeroSurvivingBranch K b
  have hNonempty : Nonempty U := by
    refine ⟨⟨⟨⊥, inferInstance⟩, ?_⟩⟩
    change (Polynomial.X : Polynomial K) ∉ (⊥ : Ideal (Polynomial K))
    simpa only [Ideal.mem_bot] using Polynomial.X_ne_zero
  have hDense : DenseRange U.ι :=
    IsOpenMap.denseRange_of_isPreirreducibleSpace _ U.ι.isOpenEmbedding.isOpenMap
  have hDex : x ∈ closure ((U : Set L)) := by
    rw [← U.range_ι, hDense.closure_eq]
    trivial
  have hNear := (image_closure_subset_closure_image (s := (U : Set L)) j.continuous) ⟨x, hDex, rfl⟩
  apply closure_mono _ hNear
  rintro _ ⟨r, hr, rfl⟩
  intro hEq
  have hp := expandedZeroSurvivingBranch_mem_punctured K b r hr
  exact standardOrigin_not_mem_punctured K (hEq ▸ hp)

/-- The two actual marked-line endpoints are the closures of the surviving
branches of the literal standard singular fibre. -/
theorem expandedZeroExceptional_attachments_mem_closure :
    (affinePoint K 0 ≫ exceptionalInclusion K) (k₀ K) ∈ closure (c₀ K ⁻¹' ({n₀ K} : Set _)ᶜ) ∧
      (infinityPoint K ≫ exceptionalInclusion K) (k₀ K) ∈ closure (c₀ K ⁻¹' ({n₀ K} : Set _)ᶜ) := by
  constructor
  · rw [exceptionalInclusion_zero_attachment]
    exact expandedZeroSurvivingBranch_mem_closure_punctured K false _
  · rw [exceptionalInclusion_infinity_attachment]
    exact expandedZeroSurvivingBranch_mem_closure_punctured K true _

/-- The ordinary Laurent overlap of the zero expansion is open inside the
actual exceptional component, hence its points lie in the interior of that component. -/
theorem expandedZeroMarkChart_mem_exceptional_interior (z : Spec (CommRingCat.of (LaurentPolynomial K))) :
    expandedMarkChart (0 : K) 0 z ∈ interior (c₀ K ⁻¹' ({n₀ K} : Set _)) := by
  let i := expandedMarkChart (0 : K) 0
  have hSub : Set.range i ⊆ c₀ K ⁻¹' ({n₀ K} : Set _) := by
    rintro _ ⟨x, rfl⟩
    change (i ≫ c₀ K) x = n₀ K
    rw [show i = _ from expandedZeroMarkChart_through_exceptionalLine K, Category.assoc,
      Category.assoc, exceptionalInclusion_contraction]
    change originalZeroNodePoint K _ = _
    congr 1
    exact Subsingleton.elim _ _
  exact interior_maximal hSub i.isOpenEmbedding.isOpen_range ⟨z, rfl⟩

end WP.AlgebraicGeometry.MarkedCurves
