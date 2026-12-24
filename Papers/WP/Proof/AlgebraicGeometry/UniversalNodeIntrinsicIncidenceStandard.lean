import Papers.WP.Proof.AlgebraicGeometry.ActualIntrinsicProjQuotientChartEvaluation
import Papers.WP.Proof.AlgebraicGeometry.UniversalNodeIntrinsicMarkOverlap
import Papers.WP.Proof.AlgebraicGeometry.UniversalNodeIncidenceProjGluing
import Papers.WP.Proof.AlgebraicGeometry.UniversalNodeExtendedGradedSymmetric
import Papers.WP.Proof.AlgebraicGeometry.GradedProjMapComparison

/-! The original intrinsic node Proj and its actual standard incidence charts
agree on both literal degree-one generators. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits WP.Geometry
open scoped WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion

namespace WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion

variable {B : Type} [CommRing B] (u w : B)
local instance actualIntrinsicIncidenceOriginalRing : CommRing (OriginalRing u w) :=
  inferInstanceAs (CommRing (NodeTensor.CoordinateRing B (u * w)))
local instance actualIntrinsicIncidenceGradedRing : CommRing (GradedIncidenceAlgebra u w) :=
  Ideal.Quotient.commRing (gradedIncidenceIdeal u w)

private abbrev A := OriginalRing u w
private abbrev D := Module.Dual (A u w) (MarkedNodeIdeal u w)
private abbrev G := symmetricPresentationGrading (A u w) (D u w)
private abbrev H := gradedIncidenceGrading u w
private abbrev e := (symmetricPresentationEquiv (A u w) (D u w)).symm.trans (markedNodeDualGradedIncidenceIso u w)
private abbrev gen := symmetricPresentationGenerator (A u w) (D u w)
private abbrev d (i : Fin 2) := Ideal.Quotient.mk (gradedIncidenceIdeal u w) (MvPolynomial.X i)

local instance actualStandardIntrinsicGrading : GradedAlgebra (G u w) := symmetricPresentation_gradedAlgebra _ _
local instance actualStandardIncidenceGrading : GradedAlgebra (H u w) := gradedIncidenceQuotientGradedAlgebra u w

private theorem e_gen (m : D u w) :
    e u w (gen u w m) = (markedNodeDualGradedIncidenceIso u w) (SymmetricAlgebra.ι (A u w) (D u w) m) := by
  rw [← symmetricPresentationEquiv_ι]
  change (markedNodeDualGradedIncidenceIso u w) ((symmetricPresentationEquiv (A u w) (D u w)).symm
    ((symmetricPresentationEquiv (A u w) (D u w)) (SymmetricAlgebra.ι (A u w) (D u w) m))) = _
  rw [AlgEquiv.symm_apply_apply]

private theorem e_left : e u w (gen u w (markedNodeDualLeft u w)) = d u w 0 :=
  (e_gen u w _).trans (markedNodeDualGradedIncidenceIso_left u w)

private theorem e_right : e u w (gen u w (markedNodeDualRight u w)) = d u w 1 :=
  (e_gen u w _).trans (markedNodeDualGradedIncidenceIso_right u w)

private theorem e_one_range : LinearMap.range ((e u w).toLinearMap.comp (gen u w)) = H u w 1 := by
  let P := (e u w).toLinearMap.comp (gen u w)
  have hSpan : H u w 1 = Submodule.span (A u w) (Set.range (d u w)) :=
    polynomialQuotient_component_one (gradedIncidenceIdeal u w)
  apply le_antisymm
  · rintro y ⟨m, rfl⟩
    obtain ⟨a, b, hm⟩ := markedNodeDual_generatorsSpan u w m
    change P m ∈ H u w 1
    rw [hm, map_add, map_smul, map_smul]
    exact (H u w 1).add_mem ((H u w 1).smul_mem _ ((e_right u w).symm ▸
      (hSpan.symm ▸ Submodule.subset_span (Set.mem_range_self (1 : Fin 2)))))
      ((H u w 1).smul_mem _ ((e_left u w).symm ▸
        (hSpan.symm ▸ Submodule.subset_span (Set.mem_range_self (0 : Fin 2)))))
  · rw [hSpan, Submodule.span_le]
    rintro y ⟨i, rfl⟩
    fin_cases i
    · exact ⟨markedNodeDualLeft u w, e_left u w⟩
    · exact ⟨markedNodeDualRight u w, e_right u w⟩

private theorem e_degree (n : ℕ) (x : SymmetricPresentation (A u w) (D u w)) :
    e u w x ∈ H u w n ↔ x ∈ G u w n := by
  have hOne : G u w 1 = LinearMap.range (gen u w) := symmetricPresentation_degreeOne _ _
  have hFor {y : SymmetricPresentation (A u w) (D u w)} (hy : y ∈ G u w 1) : e u w y ∈ H u w 1 := by
    rw [hOne] at hy
    obtain ⟨m, rfl⟩ := hy
    exact (e_one_range u w) ▸ (LinearMap.mem_range_self ((e u w).toLinearMap.comp (gen u w)) m)
  have hInv {y : GradedIncidenceAlgebra u w} (hy : y ∈ H u w 1) : (e u w).symm y ∈ G u w 1 := by
    rw [← e_one_range u w] at hy
    obtain ⟨m, hm⟩ := hy
    change e u w (gen u w m) = y at hm
    rw [← hm, AlgEquiv.symm_apply_apply, hOne]
    exact LinearMap.mem_range_self _ _
  let I := symmetricLinearityIdeal (A u w) (D u w)
  let J := gradedIncidenceIdeal u w
  have hG (m : D u w) : Ideal.Quotient.mk I (MvPolynomial.X m) ∈ G u w 1 :=
    ⟨MvPolynomial.X m, MvPolynomial.isHomogeneous_X (A u w) m, rfl⟩
  have hH (i : Fin 2) : Ideal.Quotient.mk J (MvPolynomial.X i) ∈ H u w 1 :=
    ⟨MvPolynomial.X i, MvPolynomial.isHomogeneous_X (A u w) i, rfl⟩
  constructor
  · intro hx
    have hy := polynomialQuotient_component_map J I (e u w).symm.toAlgHom (fun i => hInv (hH i)) n (e u w x) hx
    change (e u w).symm (e u w x) ∈ G u w n at hy
    rwa [AlgEquiv.symm_apply_apply] at hy
  · exact polynomialQuotient_component_map I J (e u w).toAlgHom (fun m => hFor (hG m)) n x

/-- The standard intrinsic nodal Proj is the literal incidence Proj on the original ring. -/
def markedNodeIntrinsicIncidenceIso : intrinsicSymmetricProj (A u w) (D u w) ≅ markedNodeIncidenceProj u w :=
  projectiveIsoOfDegreeAgreement (e u w).toRingEquiv (e_degree u w)

/-- The literal comparison retains the original nodal contraction. -/
theorem markedNodeIntrinsicIncidenceIso_over :
    (markedNodeIntrinsicIncidenceIso u w).hom ≫ markedNodeIncidenceProj_toOriginal u w =
      intrinsicSymmetricProj_toBase (A u w) (D u w) :=
  gradedProjAlgebraEquiv_over (e u w) (e_degree u w)

/-- The intrinsic canonical mark lands in both actual standard incidence opens. -/
theorem markedNodeIntrinsicCanonicalMark_mem_incidenceOverlap (x : Spec (CommRingCat.of B)) :
    ((markedNodeIntrinsicProjCanonicalMark u w) ≫ (markedNodeIntrinsicIncidenceIso u w).hom) x ∈
      markedNodeIncidenceProj_open u w 0 ⊓ markedNodeIncidenceProj_open u w 1 := by
  let j := markedNodeIntrinsicIncidenceIso u w
  let z := (markedNodeIntrinsicProjCanonicalMark u w) x
  have hy : j.inv (j.hom z) = z := by
    change (j.hom ≫ j.inv) z = z
    rw [Iso.hom_inv_id]
    rfl
  have hInv := gradedProjAlgebraEquiv_inv (e u w) (e_degree u w)
  have h0 : j.inv ⁻¹ᵁ Proj.basicOpen (G u w) (gen u w (markedNodeDualLeft u w)) =
      markedNodeIncidenceProj_open u w 0 := by
    rw [show j.inv = _ from hInv, Proj.map_preimage_basicOpen]
    exact congrArg (Proj.basicOpen (H u w)) (e_left u w)
  have h1 : j.inv ⁻¹ᵁ Proj.basicOpen (G u w) (gen u w (markedNodeDualRight u w)) =
      markedNodeIncidenceProj_open u w 1 := by
    rw [show j.inv = _ from hInv, Proj.map_preimage_basicOpen]
    exact congrArg (Proj.basicOpen (H u w)) (e_right u w)
  let L := Proj.basicOpen (G u w) (gen u w (markedNodeDualLeft u w))
  let R := Proj.basicOpen (G u w) (gen u w (markedNodeDualRight u w))
  have hL : x ∈ markedNodeIntrinsicProjCanonicalMark u w ⁻¹ᵁ L := by
    change x ∈ markedNodeIntrinsicProjCanonicalMark u w ⁻¹ᵁ Proj.basicOpen (G u w) (gen u w (markedNodeDualLeft u w))
    rw [markedNodeIntrinsicProjCanonicalMark_preimage_left]
    trivial
  have hR : x ∈ markedNodeIntrinsicProjCanonicalMark u w ⁻¹ᵁ R := by
    change x ∈ markedNodeIntrinsicProjCanonicalMark u w ⁻¹ᵁ Proj.basicOpen (G u w) (gen u w (markedNodeDualRight u w))
    rw [markedNodeIntrinsicProjCanonicalMark_preimage_right]
    trivial
  change j.hom z ∈ _
  rw [← h0, ← h1]
  refine ⟨?_, ?_⟩
  · change j.inv (j.hom z) ∈ L
    rw [hy]
    exact hL
  · change j.inv (j.hom z) ∈ R
    rw [hy]
    exact hR


section SchemeMark

open HomogeneousLocalization

local instance incidenceExpansionChartCommRing (a : B) : CommRing (NodeTensor.CoordinateRing B a) :=
  Ideal.Quotient.commRing (NodeTensor.equationIdeal B a)

private theorem e_reverse_degree : ∀ n z, (e u w).symm z ∈ G u w n ↔ z ∈ H u w n := by
  intro n z
  simpa only [AlgEquiv.apply_symm_apply] using (e_degree u w n ((e u w).symm z)).symm

private abbrev incidenceRestriction := gradedAlgebraEquivMap (e u w).symm (e_reverse_degree u w)
private abbrev markRestriction := symmetricProjGradedRestriction (originalMark u w).toRingHom
  (markedNodeIntrinsicProjLine u w)
private abbrev composedRestriction := (markRestriction u w).comp (incidenceRestriction u w)
private abbrev evaluateMark := intrinsicMarkLineEvaluation (LinearEquiv.refl B B)

private theorem incidenceRestriction_left : incidenceRestriction u w (d u w 0) = gen u w (markedNodeDualLeft u w) := by
  change (e u w).symm (d u w 0) = _
  rw [← e_left u w, AlgEquiv.symm_apply_apply]

private theorem incidenceRestriction_right : incidenceRestriction u w (d u w 1) = gen u w (markedNodeDualRight u w) := by
  change (e u w).symm (d u w 1) = _
  rw [← e_right u w, AlgEquiv.symm_apply_apply]

private theorem composedRestriction_left : evaluateMark (B := B) (composedRestriction u w (d u w 0)) = 1 := by
  change evaluateMark (B := B) (markRestriction u w (incidenceRestriction u w (d u w 0))) = 1
  rw [incidenceRestriction_left]
  change evaluateMark (B := B) (symmetricPresentationSemilinear (originalMark u w).toRingHom
    (markedNodeIntrinsicProjLine u w) (gen u w (markedNodeDualLeft u w))) = 1
  rw [symmetricPresentationSemilinear_generator, intrinsicMarkLineEvaluation_generator]
  exact markedNodeIntrinsicProjLine_left u w

private theorem composedRestriction_right : evaluateMark (B := B) (composedRestriction u w (d u w 1)) = 1 := by
  change evaluateMark (B := B) (markRestriction u w (incidenceRestriction u w (d u w 1))) = 1
  rw [incidenceRestriction_right]
  change evaluateMark (B := B) (symmetricPresentationSemilinear (originalMark u w).toRingHom
    (markedNodeIntrinsicProjLine u w) (gen u w (markedNodeDualRight u w))) = 1
  rw [symmetricPresentationSemilinear_generator, intrinsicMarkLineEvaluation_generator]
  exact markedNodeIntrinsicProjLine_right u w

private theorem composedRestriction_coeff (z : A u w) :
    evaluateMark (B := B) (composedRestriction u w (algebraMap (A u w) (GradedIncidenceAlgebra u w) z)) =
      originalMark u w z := by
  change evaluateMark (B := B) (symmetricPresentationSemilinear (originalMark u w).toRingHom
    (markedNodeIntrinsicProjLine u w) ((e u w).symm (algebraMap (A u w) (GradedIncidenceAlgebra u w) z))) = _
  rw [(e u w).symm.commutes, symmetricPresentationSemilinear_coeff, (evaluateMark (B := B)).commutes]
  rfl

private abbrev expandedLeftOverlapEval := (laurentMark B).toRingHom.comp (leftOverlap w).toRingHom

private theorem expandedLeftOverlapEval_first : expandedLeftOverlapEval (B := B) w (branchCoordinate w false) = 1 := by
  change laurentMark B (leftOverlap w (branchCoordinate w false)) = 1
  have h : leftOverlap w (branchCoordinate w false) = LaurentPolynomial.T 1 := by
    change NodeLaurent.coordinateMap B w false
      (Ideal.Quotient.mk (NodeTensor.equationIdeal B w) (WP.Geometry.NodeAlgebra.innerX B)) = _
    rw [NodeLaurent.coordinateMap_mk, NodeLaurent.planeMap_inner]
    rfl
  rw [h]
  change LaurentPolynomial.eval₂ (RingHom.id B) 1 (LaurentPolynomial.T 1) = 1
  rw [LaurentPolynomial.eval₂_T, one_zpow]
  rfl

private theorem incidenceMarkEvaluation_eq :
    (evaluateMark (B := B)).toRingHom.comp (composedRestriction u w).toRingHom =
      (expandedLeftOverlapEval (B := B) w).comp (leftIncidenceProjectiveEvaluation u w) := by
  apply Ideal.Quotient.ringHom_ext
  apply MvPolynomial.ringHom_ext
  · intro z
    change evaluateMark (B := B) (composedRestriction u w (algebraMap (A u w) (GradedIncidenceAlgebra u w) z)) =
      expandedLeftOverlapEval (B := B) w (leftIncidenceProjectiveEvaluation u w (algebraMap (A u w) (GradedIncidenceAlgebra u w) z))
    rw [composedRestriction_coeff, leftIncidenceProjectiveEvaluation_coefficients]
    exact (AlgHom.congr_fun (laurentMark_contractLeft u w) z).symm
  · intro i
    fin_cases i
    · change evaluateMark (B := B) (composedRestriction u w (d u w 0)) =
        expandedLeftOverlapEval (B := B) w (leftIncidenceProjectiveEvaluation u w (d u w 0))
      rw [composedRestriction_left, leftIncidenceProjectiveEvaluation_first, map_one]
    · change evaluateMark (B := B) (composedRestriction u w (d u w 1)) =
        expandedLeftOverlapEval (B := B) w (leftIncidenceProjectiveEvaluation u w (d u w 1))
      rw [composedRestriction_right, leftIncidenceProjectiveEvaluation_second, expandedLeftOverlapEval_first]

private theorem incidenceMarkChartEvaluation_eq :
    actualRankOneProjChartEvaluation (LinearEquiv.refl B B) (composedRestriction u w) (d u w 0)
      (composedRestriction_left u w) =
      (expandedLeftOverlapEval (B := B) w).comp (leftIncidenceProjChartEvaluation u w) := by
  apply RingHom.ext
  intro z
  obtain ⟨n, x, hx, rfl⟩ := Away.mk_surjective (H u w) (gradedIncidence_variable_degreeOne u w 0) z
  rw [actualRankOneProjChartEvaluation_mk, RingHom.comp_apply]
  have hh := RingHom.congr_fun (incidenceMarkEvaluation_eq u w) x
  change evaluateMark (B := B) (composedRestriction u w x) =
    expandedLeftOverlapEval (B := B) w (leftIncidenceProjectiveEvaluation u w x) at hh
  rw [hh]
  congr 1
  let F := leftIncidenceProjectiveEvaluation u w
  have hEval : F (d u w 0) * 1 = 1 := by rw [mul_one]; exact leftIncidenceProjectiveEvaluation_first u w
  have hUnit : IsUnit (F (d u w 0)) := by
    rw [show F (d u w 0) = 1 from leftIncidenceProjectiveEvaluation_first u w]
    exact isUnit_one
  change F x = Localization.awayLift F (d u w 0) hUnit (Localization.mk x ⟨(d u w 0) ^ n, n, rfl⟩)
  symm
  simpa only [one_pow, mul_one] using Localization.awayLift_mk F (d u w 0) x 1 hEval n

/-- The canonical intrinsic scheme section is the actual marked section of
the expansion under the original graded incidence comparison. -/
theorem markedNodeIntrinsicProjCanonicalMark_eq_expandedMark :
    markedNodeIntrinsicProjCanonicalMark u w ≫ (markedNodeIntrinsicIncidenceIso u w).hom =
      expandedMark u w ≫ (expandedIncidenceProjIso u w).hom := by
  let E := (originalMark u w).toRingHom
  let L := markedNodeIntrinsicProjLine u w
  have hSurj : Function.Surjective L := markedNodeDualCanonicalLine_surjective u w
  have hSpan : Submodule.span B (Set.range L) = ⊤ := by rw [Set.range_eq_univ.mpr hSurj, Submodule.span_univ]
  let hR := symmetricProjGradedRestriction_irrelevant E L hSpan
  let hI := gradedAlgebraEquivMap_irrelevant (e u w).symm (e_reverse_degree u w)
  let : IsIso (intrinsicSymmetricProj_toBase B B) := intrinsicSymmetricProj_toBase_isIso_of_rankOne (LinearEquiv.refl B B)
  change (inv (intrinsicSymmetricProj_toBase B B) ≫ Proj.map (markRestriction u w) hR) ≫
    Proj.map (incidenceRestriction u w) hI = expandedMark u w ≫ (expandedIncidenceProjIso u w).hom
  rw [Category.assoc, ← Proj.map_comp, actualRankOneProjSection_chart (LinearEquiv.refl B B)
    (composedRestriction u w) (d u w 0) _ (gradedIncidence_variable_degreeOne u w 0) (composedRestriction_left u w),
    incidenceMarkChartEvaluation_eq]
  change _ = expandedMark u w ≫ expandedToIncidenceProj u w
  rw [expandedMark, expandedMarkChart, Category.assoc, Category.assoc, expandedToIncidenceProj, pushout.inl_desc]
  change _ = Spec.map (CommRingCat.ofHom (laurentMark B).toRingHom) ≫
    Spec.map (CommRingCat.ofHom (leftOverlap w).toRingHom) ≫ leftIncidenceProjChartInclusion u w
  rw [leftIncidenceProjChartInclusion, ← Spec.map_comp_assoc, ← Spec.map_comp_assoc]
  rfl

end SchemeMark

end WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion
