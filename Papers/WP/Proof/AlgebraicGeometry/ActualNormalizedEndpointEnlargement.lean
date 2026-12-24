import Papers.WP.Proof.AlgebraicGeometry.ActualEndpointTwistUnit
import Papers.WP.Proof.Geometry.Node.ProjectiveLineInfinityComplement
import Papers.WP.Proof.Geometry.Node.ProjectiveLineGlobalSections

/-! Enlarge the original normalized special divisor to the reduced endpoint pair
on the same component, and prove the pair is an effective Cartier divisor. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus WP.AlgebraicGeometry.ProjectiveH1
open WP.Geometry.NonzeroProjectiveLine WP.Geometry.ProjectiveNodeComponents
open WP.Geometry.ProjectiveLineSpecialPoints WP.Geometry.ProjectiveLineRigidity
open WP.Geometry.ProjectiveLineSections Scheme.IdealSheafData
open scoped WP.Geometry.NonzeroProjectiveLine WP.Geometry.ProjectiveNodeComponents

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] {X : Scheme.{0}}

private theorem endpointPair (E : X ≅ projectiveLine K) :
    ∃ (Z : Scheme.{0}) (d : Z ⟶ X), IsClosedImmersion d ∧ IsReduced Z ∧ Finite ↥Z ∧
      Set.range (d ≫ E.hom) =
        Set.range (affinePoint K 0) ∪ Set.range (infinityPoint K) := by
  let _ := lineStructure_proper K
  let _ : IsClosedImmersion (affinePoint K 0) :=
    isClosedImmersion_of_comp_eq_id (lineStructureMorphism K) _ (affineZero_ground K)
  let S := Set.range (affinePoint K 0) ∪ Set.range (infinityPoint K)
  have hs : IsClosed S := by
    apply (affinePoint K 0).isClosedEmbedding.isClosed_range.union
    rw [infinity_range]
    exact (lineZChart K).isOpen.isClosed_compl
  have hf : S.Finite := (Set.finite_range _).union (Set.finite_range _)
  let T : Closeds X := ⟨E.hom ⁻¹' S, hs.preimage E.hom.continuous⟩
  let D := vanishingIdeal T
  let d := D.subschemeι
  have hr : Set.range d = E.hom ⁻¹' S := by
    rw [show d = D.subschemeι from rfl, range_subschemeι]
    exact coe_support_vanishingIdeal T
  have he : Set.range (d ≫ E.hom) = S := by
    change Set.range (E.hom ∘ d) = _
    rw [Set.range_comp, hr, Set.image_preimage_eq _ E.hom.surjective]
  refine ⟨D.subscheme, d, inferInstance, vanishingIdeal_subscheme_isReduced T, ?_, he⟩
  let _ : Finite S := hf
  exact Finite.of_injective (fun z : D.subscheme => (⟨(d ≫ E.hom) z, he ▸ ⟨z, rfl⟩⟩ : S))
    (fun _ _ h => (d ≫ E.hom).isClosedEmbedding.injective (congrArg Subtype.val h))

variable [IsAlgClosed K] [CharZero K] [IsReduced X] [IsNoetherian X]
    (q : X ⟶ Spec (CommRingCat.of K)) [IsProper q]
    {n : ℕ} (e : Fin (n + 1) ≃ IrreducibleComponent X) (j : Fin (n + 1))

private abbrev N := actualIntegralSchemeNormalization (actualReducedCurveComponent (e j))
private abbrev ν := actualIntegralSchemeNormalizationMap (actualReducedCurveComponent (e j))
private abbrev i := actualReducedCurveComponentι (e j)
private abbrev r := ν e j ≫ i e j ≫ q

set_option maxHeartbeats 1600000 in
-- Use integrally closed affine rings on this very normalization.
private theorem endpointRegular {Z : Scheme.{0}} [Finite ↥Z]
    (d : Z ⟶ N e j) [IsClosedImmersion d] (hNodal : AtWorstNodal q) :
    ActualEndpointRegular d := by
  let A := actualReducedCurveComponent (e j)
  let v := actualIntegralSchemeNormalizationMap A
  let p := i e j ≫ q
  have hi : Set.range (i e j) = (e j).val := by
    rw [i, actualReducedCurveComponentι, range_subschemeι]
    rfl
  have hA : topologicalKrullDim A = 1 :=
    actualNodal_closedComponent_dimension_eq_one q hNodal (i e j) (hi.symm ▸ (e j).property)
  let _ : IsFinite v := actualIntegralSchemeNormalizationMap_finite p
  have hN : topologicalKrullDim (N e j) = 1 :=
    actualIntegralCurveNormalization_dimension_eq_one p hA
  intro x
  apply actualFiniteClosedCurveIdeal_effectiveCartier_of_normal_affine_cover (v ≫ p) d hN _ x
  intro y
  obtain ⟨U, hU, hy, _⟩ :=
    exists_isAffineOpen_mem_and_subset (U := (⊤ : A.Opens)) (x := v y) (by simp)
  let _ : Nonempty U := ⟨⟨v y, hy⟩⟩
  let B := Γ(A, U)
  let _ : IsFractionRing B A.functionField := functionField_isFractionRing_of_isAffineOpen A U hU
  let _ : IsIntegrallyClosed (integralClosure B A.functionField) :=
    integralClosure.isIntegrallyClosedOfFiniteExtension A.functionField
  exact ⟨⟨v ⁻¹ᵁ U, hU.preimage v⟩, hy, IsIntegrallyClosed.of_equiv
    (actualIntegralSchemeNormalization_affineSectionsIso A U hU).symm.commRingCatIsoToRingEquiv⟩

/-- The enlarged Cartier divisor is on the same curve, contains the original
divisor, and is identified over the ground field with zero and infinity. -/
theorem exists_actualNormalizedEndpointEnlargement {m : ℕ}
    (s : Fin m → (Spec (CommRingCat.of K) ⟶ X)) (hs : ∀ k, s k ≫ q = 𝟙 _)
    (hNodal : AtWorstNodal q) (hDim : topologicalKrullDim X ≤ 1)
    (hGenus : Module.finrank K (nativeStructureCohomology (r q e j) 1) = 0)
    (hPoints : Nat.card (originalNormalizedSpecialPoints q e s j) ≤ 2) :
    ∃ (E : N e j ≅ projectiveLine K) (Z : Scheme.{0}) (d : Z ⟶ N e j),
      E.hom ≫ lineStructureMorphism K = r q e j ∧
      IsClosedImmersion d ∧ IsReduced Z ∧
      Set.range (actualNormalizedComponentSpecialDivisorι q e s j hs) ⊆ Set.range d ∧
      Set.range (d ≫ E.hom) =
        Set.range (affinePoint K 0) ∪ Set.range (infinityPoint K) ∧
      ActualEndpointRegular d := by
  obtain ⟨E, hE, hh⟩ := exists_actualNormalizedAtMostTwoProjectiveLine q e j s hs hNodal
    hDim hGenus hPoints
  obtain ⟨Z, d, hd, hZ, hf, he⟩ := endpointPair E
  refine ⟨E, Z, d, hE, hd, hZ, ?_, he, endpointRegular q e j d hNodal⟩
  rw [← he] at hh
  rintro _ ⟨x, rfl⟩
  obtain ⟨y, hy⟩ := hh ⟨x, rfl⟩
  exact ⟨y, E.hom.injective hy⟩

end WP.AlgebraicGeometry.MarkedCurves
