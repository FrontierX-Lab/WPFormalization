import Papers.WP.Proof.AlgebraicGeometry.UniversalNodeExceptionalRigidity
import Papers.WP.Proof.AlgebraicGeometry.UniversalNodeContractionCoordinateLocalIso

/-! The puncture of each original surviving branch is non-exceptional. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial
open WP.Geometry.NodeAlgebra

namespace WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion

variable (K : Type) [Field K]

/-- The affine coordinate away from each genuine attachment point lies over the
unchanged punctured original node. -/
theorem expandedZeroSurvivingBranch_mem_punctured (b : Bool)
    (x : PrimeSpectrum (Polynomial K)) (hx : (Polynomial.X : Polynomial K) ∉ x.asIdeal) :
    contraction (0 : K) 0 (expandedZeroSurvivingBranch K b x) ∈ originalNodePuncturedOpen (0 : K) 0 := by
  rw [mem_originalNodePuncturedOpen_iff]
  cases b
  · left
    change branchCoordinate ((0 : K) * 0) false ∉
      ((expandedZeroSurvivingBranch K false ≫ contraction (0 : K) 0) x).asIdeal
    rw [expandedZeroSurvivingBranch, Category.assoc, contraction]
    change branchCoordinate ((0 : K) * 0) false ∉
      ((Spec.map (_ : CommRingCat.of (NodeTensor.CoordinateRing K (0 : K)) ⟶
        CommRingCat.of (Polynomial K)) ≫ (pushout.inr (overlapToNodalChart (0 : K) false)
        (overlapToNodalChart (0 : K) true) ≫
        (pushout.desc _ _ _ : expandedCurve (0 : K) 0 ⟶
          Spec (CommRingCat.of (OriginalRing (0 : K) 0))))) x).asIdeal
    rw [pushout.inr_desc, ← Spec.map_comp]
    change _ ∉ x.asIdeal
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply]
    have h : (contractRight (0 : K) 0).toRingHom (branchCoordinate ((0 : K) * 0) false) =
        branchCoordinate (0 : K) false :=
      (contractionChart_branchCoordinates (0 : K) 0).2.2.1
    rw [h]
    change Polynomial.aevalAeval (Polynomial.X : Polynomial K) 0 (innerX K) ∉ x.asIdeal
    rw [innerX, Polynomial.aevalAeval_X]
    exact hx
  · right
    change branchCoordinate ((0 : K) * 0) true ∉
      ((expandedZeroSurvivingBranch K true ≫ contraction (0 : K) 0) x).asIdeal
    rw [expandedZeroSurvivingBranch, Category.assoc, contraction]
    change branchCoordinate ((0 : K) * 0) true ∉
      ((Spec.map (_ : CommRingCat.of (NodeTensor.CoordinateRing K (0 : K)) ⟶
        CommRingCat.of (Polynomial K)) ≫ (pushout.inl (overlapToNodalChart (0 : K) false)
        (overlapToNodalChart (0 : K) true) ≫
        (pushout.desc _ _ _ : expandedCurve (0 : K) 0 ⟶
          Spec (CommRingCat.of (OriginalRing (0 : K) 0))))) x).asIdeal
    rw [pushout.inl_desc, ← Spec.map_comp]
    change _ ∉ x.asIdeal
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply]
    have h : (contractLeft (0 : K) 0).toRingHom (branchCoordinate ((0 : K) * 0) true) =
        branchCoordinate (0 : K) true :=
      (contractionChart_branchCoordinates (0 : K) 0).2.1
    rw [h]
    change Polynomial.aevalAeval (0 : Polynomial K) Polynomial.X (outerY K) ∉ x.asIdeal
    rw [outerY, Polynomial.aevalAeval_Y]
    exact hx

/-- An automorphism over the original contraction fixes a surviving branch:
its puncture is fixed, and is dense in the reduced affine line. -/
theorem expandedZeroSurvivingBranch_fixed (b : Bool)
    (e : expandedCurve (0 : K) 0 ≅ expandedCurve (0 : K) 0)
    (he : e.hom ≫ contraction (0 : K) 0 = contraction (0 : K) 0) :
    expandedZeroSurvivingBranch K b ≫ e.hom = expandedZeroSurvivingBranch K b := by
  let L := Spec (CommRingCat.of (Polynomial K))
  let V : L.Opens := PrimeSpectrum.basicOpen (Polynomial.X : Polynomial K)
  let c := contraction (0 : K) 0
  let U := c ⁻¹ᵁ originalNodePuncturedOpen (0 : K) 0
  let j := expandedZeroSurvivingBranch K b
  have : Nonempty V := by
    refine ⟨⟨⟨⊥, inferInstance⟩, ?_⟩⟩
    change (Polynomial.X : Polynomial K) ∉ (⊥ : Ideal (Polynomial K))
    simpa only [Ideal.mem_bot] using Polynomial.X_ne_zero
  have : IsDominant V.ι :=
    ⟨IsOpenMap.denseRange_of_isPreirreducibleSpace _ V.ι.isOpenEmbedding.isOpenMap⟩
  have : IsReduced L := inferInstanceAs (IsReduced (Spec (CommRingCat.of (Polynomial K))))
  have : IsProper c := contraction_isProper_of_incidenceProj (0 : K) 0
  have hRange : Set.range (V.ι ≫ j) ⊆ Set.range U.ι := by
    rintro _ ⟨x, rfl⟩
    refine ⟨⟨j x.val, ?_⟩, rfl⟩
    exact expandedZeroSurvivingBranch_mem_punctured K b x.val x.property
  let h := IsOpenImmersion.lift U.ι (V.ι ≫ j) hRange
  have hLift : h ≫ U.ι = V.ι ≫ j := IsOpenImmersion.lift_fac _ _ _
  change j ≫ e.hom = j
  apply ext_of_isDominant_of_isSeparated c (by rw [Category.assoc, he]) V.ι
  rw [← Category.assoc, ← hLift, Category.assoc, expandedZero_punctured_fixed K e he]

/-- Forgetting the new mark has trivial automorphism kernel on the genuine
node expansion with its original exceptional marking. -/
theorem expandedZero_rigid_over_contraction
    (e : expandedCurve (0 : K) 0 ≅ expandedCurve (0 : K) 0)
    (he : e.hom ≫ contraction (0 : K) 0 = contraction (0 : K) 0)
    (hm : expandedMark (0 : K) 0 ≫ e.hom = expandedMark (0 : K) 0) :
    e = Iso.refl _ :=
  expandedZero_rigid_over_contraction_of_survivingBranches K e he hm
    (fun b => expandedZeroSurvivingBranch_fixed K b e he)

end WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion
