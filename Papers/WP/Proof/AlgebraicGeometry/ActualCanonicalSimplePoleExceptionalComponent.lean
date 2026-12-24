import Papers.WP.Proof.AlgebraicGeometry.ActualCanonicalSimplePoleDegreeOne
import Papers.WP.Proof.AlgebraicGeometry.ActualCanonicalFieldDichotomy
import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkAffineCartesianRestriction

/-! The original normalized pole identifies the reduced contracted component
of every original geometric fibre with the projective line. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.AlgebraicGeometry WP.Geometry.Prestable
open WP.Geometry.NonzeroProjectiveLine WP.Geometry.ProjectiveNodeComponents
open WP.Geometry.RelativeP1 WP.Geometry.GroundSections
open scoped WP.Geometry.RelativeP1

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R K : Type} [CommRing R] [Field K] {g : ℕ}
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g 1)
    (y : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of R))

private abbrev X := F.prestable.curve
private abbrev p := F.prestable.projection
private abbrev σ := F.prestable.marks 0
private abbrev C := (cartesianStableFamily F y).prestable.curve
private abbrev q := (cartesianStableFamily F y).prestable.projection
private abbrev v := pullback.fst (p F) y
private abbrev τ := (cartesianStableFamily F y).prestable.marks 0
private abbrev x := τ F y (IsLocalRing.closedPoint K)
private abbrev ν (A : IrreducibleComponent (C F y)) := actualReducedCurveComponentι A
private abbrev i (A : IrreducibleComponent (C F y)) := ν F y A ≫ v F y

/-- The projective coordinate and its exact marked fibre on a genuine
reduced component of the original geometric curve. -/
structure ActualSimplePoleComponentIso {W : (X F).Opens}
    (s : @ActualMarkSimplePole _ _ (σ F) (stableMarked_section_isClosedImmersion F 0) W)
    (A : IrreducibleComponent (C F y)) where
  inside : i F y A ⁻¹ᵁ W = ⊤
  j : Spec (CommRingCat.of K) ⟶ actualReducedCurveComponent A
  mark : j ≫ ν F y A = τ F y
  iso : actualReducedCurveComponent A ≅ projectiveLine K
  ground : iso.hom ≫ lineStructureMorphism K = ν F y A ≫ q F y
  pole : IsPullback j (𝟙 _) iso.hom (ActualMarkSimplePole.polePoint K)
  finite : ∀ z, iso.hom z ∉ (linePolynomialChart K true).opensRange ↔ z ∈ Set.range j
  formula :
    letI := stableMarked_section_isClosedImmersion F 0
    let V := i F y A ⁻¹ᵁ (W ⊓ actualSectionComplement (σ F))
    let f := (i F y A).app (W ⊓ actualSectionComplement (σ F)) s.f
    V.ι ≫ iso.hom = sectionMorphism (V.ι ≫ ν F y A ≫ q F y) (V.topIso.inv f) ≫
      linePolynomialChart K true

variable [IsAlgClosed K]

omit [IsAlgClosed K] in
private theorem cartesian_mark : IsPullback (τ F y) y (v F y) (σ F) := by
  have h : IsPullback (τ F y ≫ q F y) y y (σ F ≫ p F) := by
    rw [(cartesianStableFamily F y).prestable.section_eq, F.prestable.section_eq]
    exact IsPullback.id_horiz y
  exact h.of_right (cartesianMarks_fst (p F) y F.prestable.marks F.prestable.section_eq 0)
    (IsPullback.of_hasPullback (p F) y).flip

set_option maxHeartbeats 2600000 in
-- The original reduced component is enough, without normalizing it or assuming smoothness.
/-- The actual pole has degree one on any component of the geometric fibre
through the mark that lies in its domain. -/
theorem actualSimplePoleComponentIso_exists {W : (X F).Opens}
    (s : @ActualMarkSimplePole _ _ (σ F) (stableMarked_section_isClosedImmersion F 0) W)
    (A : IrreducibleComponent (C F y)) (hA : x F y ∈ A.val) (hi : i F y A ⁻¹ᵁ W = ⊤) :
    Nonempty (ActualSimplePoleComponentIso F y s A) := by
  let : IsClosedImmersion (σ F) := stableMarked_section_isClosedImmersion F 0
  let : IsClosedImmersion (τ F y) := stableMarked_section_isClosedImmersion _ 0
  let : IsNoetherian (C F y) := actualPointedPrestableGeometricFibre_isNoetherian F.prestable y
  let : IsReduced (C F y) := actualPointedPrestableGeometricFibre_isReduced F.prestable y
  let : IsProper (q F y) := (F.prestable.geometricFibres K y).proper
  let Z := actualReducedCurveComponent A
  let : IsReduced Z := vanishingIdeal_subscheme_isReduced _
  have hR : Set.range (ν F y A) = A.val := by
    rw [ν, actualReducedCurveComponentι, Scheme.IdealSheafData.range_subschemeι]
    rfl
  have hC : Set.range (ν F y A) ∈ irreducibleComponents (C F y) := hR.symm ▸ A.property
  let : IsIntegral Z := actualReducedClosedComponent_isIntegral (ν F y A) hC
  have hDim : topologicalKrullDim Z = 1 :=
    actualNodal_closedComponent_dimension_eq_one (q F y)
      (F.prestable.geometricFibres K y).nodal (ν F y A) hC
  have ht : Set.range (τ F y) ⊆ Set.range (ν F y A) := by
    rw [hR]
    rintro _ ⟨z,rfl⟩
    rw [Subsingleton.elim z (IsLocalRing.closedPoint K)]
    exact hA
  obtain ⟨j,hj⟩ := reducedClosedImmersion_exists_lift_of_range_subset (τ F y) (ν F y A) ht
  have H₀ : IsPullback j (𝟙 _) (ν F y A) (τ F y) :=
    IsPullback.of_vert_isIso_mono ⟨hj.trans (Category.id_comp _).symm⟩
  have H : IsPullback j y (i F y A) (σ F) := by
    have H' := H₀.paste_vert (cartesian_mark F y)
    rw [Category.id_comp] at H'
    exact H'
  have hq : j ≫ ν F y A ≫ q F y = 𝟙 _ := by
    rw [← Category.assoc, hj]
    exact (cartesianStableFamily F y).prestable.section_eq 0
  let : IsAffineHom (v F y) := MorphismProperty.pullback_fst _ _ (inferInstance : IsAffineHom y)
  let : IsAffineHom (i F y A) := by unfold i; infer_instance
  obtain ⟨e,he,hj',hf,hf'⟩ := s.exists_projectiveIso (i F y A) (ν F y A ≫ q F y)
    j hDim hi H hq (s.U.property.preimage _)
  exact ⟨⟨hi,j,hj,e,he,hj',hf,hf'⟩⟩

section Contraction

variable [IsNoetherianRing R] [Algebra ℂ R]
    (D : ActualStableCanonicalFiniteFramesArbitraryBase F) (h : 2 < 2 * g)

private abbrev O (l : Fin D.size) : (X F).Opens := (D.opens l).val
private abbrev u (l j : Fin D.size) : Γ(X F, O F D l ⊓ O F D j) :=
  actualOpenFrameTransition (O F D) D.frame l j
private abbrev a := actualAffineSectionProj_generatedMap (O F D) (u F D) (p F)
  (fun l j => (actualOpenFrameTransition (O F D) D.frame l j).isUnit)
private abbrev c := actualForgetOnlyMarkCanonical_globalImageMap F
  (O F D) D.frame D.covers (fun l => (D.opens l).property) h

variable [Algebra ℂ K] [CharZero K]
    (D' : ActualStableCanonicalFiniteFramesArbitraryBase (cartesianStableFamily F y))

set_option maxRecDepth 5500 in
set_option maxHeartbeats 5500000 in
-- Compare the actual global canonical sections with the sections of each geometric fibre.
/-- Every geometric canonical map either is an isomorphism or contracts
exactly one reduced component. The same pole on the original family gives an
isomorphism of that component with the line, with the mark as its unique pole. -/
theorem actualCanonicalSimplePole_geometricDichotomy (B : (a F D).image.affineOpens)
    (s : @ActualMarkSimplePole _ _ (σ F) (stableMarked_section_isClosedImmersion F 0)
      (c F D h ⁻¹ᵁ B.val)) :
    let c' := c (cartesianStableFamily F y) D' h
    IsIso c' ∨ ∃ A : IrreducibleComponent (C F y), x F y ∈ A.val ∧
      (∀ z w, c' z = c' w ↔ z = w ∨ z ∈ A.val ∧ w ∈ A.val) ∧
      Nonempty (ActualSimplePoleComponentIso F y s A) := by
  let : IsClosedImmersion (σ F) := stableMarked_section_isClosedImmersion F 0
  let G := cartesianStableFamily F y
  let c' := c G D' h
  rcases actualCanonicalField_dichotomy G D' h with h₀ | ⟨A,hx,hA⟩
  · exact Or.inl h₀
  refine Or.inr ⟨A,hx,hA,actualSimplePoleComponentIso_exists F y s A hx ?_⟩
  let _ : Algebra R K := (Spec.preimage y).hom.toAlgebra
  have he : ∃ b : (a G D').image ⟶ (a F D).image, c' ≫ b = v F y ≫ c F D h := by
    have hy : Spec.algebraMap R K = y := Spec.map_preimage y
    unfold c' G v
    clear hA c'
    revert D'
    erw [← hy]
    intro N
    let L := cartesianStableFamily F (Spec.algebraMap R K)
    let m := MarkedFamilyIso.refl L.prestable.projection L.prestable.marks
    obtain ⟨b,_,hb⟩ :=
      actualForgetOnlyMarkCanonicalImage_arbitraryBaseChangeOfMarkedIso F D L N m h
    exact ⟨b, hb.trans (congrArg (· ≫ c F D h) (Category.id_comp _))⟩
  obtain ⟨b,hb⟩ := he
  have hm : v F y (x F y) ∈ c F D h ⁻¹ᵁ B.val := by
    have hτ : τ F y ≫ v F y = y ≫ σ F :=
      cartesianMarks_fst (p F) y F.prestable.marks F.prestable.section_eq 0
    apply s.inside
    apply s.covers
    exact ⟨y (IsLocalRing.closedPoint K),
      congrArg (fun r : Spec (CommRingCat.of K) ⟶ X F => r (IsLocalRing.closedPoint K)) hτ.symm⟩
  have hR : Set.range (ν F y A) = A.val := by
    rw [ν, actualReducedCurveComponentι, Scheme.IdealSheafData.range_subschemeι]
    rfl
  apply top_unique
  intro z _
  have hz : ν F y A z ∈ A.val := hR ▸ Set.mem_range_self z
  have hp : c' (ν F y A z) = c' (x F y) :=
    (hA _ _).mpr (Or.inr ⟨hz,hx⟩)
  have hq : (v F y ≫ c F D h) (ν F y A z) = (v F y ≫ c F D h) (x F y) := by
    rw [← hb]
    exact congrArg b hp
  change (v F y ≫ c F D h) (ν F y A z) ∈ B.val
  rw [hq]
  exact hm

end Contraction

end WP.AlgebraicGeometry.MarkedCurves
