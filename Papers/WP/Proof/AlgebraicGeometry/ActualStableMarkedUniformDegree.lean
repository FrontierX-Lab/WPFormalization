import Papers.WP.Proof.AlgebraicGeometry.ActualStableComplexPowerChartMorphism
import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteDegreeProjDetection
import Papers.WP.Proof.AlgebraicGeometry.ActualStableLogarithmicMarkedIsoArbitraryBase
import Papers.WP.Proof.AlgebraicGeometry.GradedProjMapComparison

/-! A single logarithmic power, fixed before any test algebra, detects
the actual marked isomorphisms into a stable family. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves

section Compact

variable {R C : Type} [CommRing R] [CommRing C] [Algebra R C]
    (U : ℕ → Submodule R C) [GradedAlgebra U]

private theorem uniformBound [CompactSpace (Proj U)]
    [LocallyOfFiniteType (gradedProjToCoefficients U)] (m : ℕ) :
    ∃ d, m ≤ d ∧
      ∀ {K E D : Type} [CommRing K] [Algebra R K] [CommRing E] [CommRing D]
        [Algebra K E] [Algebra K D] {W : ℕ → Submodule K E} {V : ℕ → Submodule K D}
        [GradedAlgebra W] [GradedAlgebra V]
        (π : Proj W ⟶ Proj U) (φ : U →+*ᵍ W),
        (∀ r, φ (algebraMap R C r) = algebraMap K E (algebraMap R K r)) →
        ActualGradedChartMorphism φ π →
        ∀ (a b : E ≃ₐ[K] D) (ha : ∀ n x, a x ∈ V n ↔ x ∈ W n)
          (hb : ∀ n x, b x ∈ V n ↔ x ∈ W n),
        (∀ x ∈ W d, a x = b x) →
        (projectiveIsoOfDegreeAgreement a.toRingEquiv ha).inv ≫ π =
          (projectiveIsoOfDegreeAgreement b.toRingEquiv hb).inv ≫ π := by
  obtain ⟨d, hd, _, bound⟩ := exists_actualGradedChartMorphism_singleDegree U m
  refine ⟨d, hd, ?_⟩
  intro K E D _ _ _ _ _ _ W V _ _ π φ hφ hπ a b ha hb h
  have ca := actualGradedChartMorphism_map _ (gradedAlgebraEquivMap_irrelevant a ha)
  have cb := actualGradedChartMorphism_map _ (gradedAlgebraEquivMap_irrelevant b hb)
  refine bound _ _ (hπ.comp ca) (hπ.comp cb) ?_ (fun x hx => h (φ x) (φ.map_mem hx))
  intro r
  change a (φ (algebraMap R C r)) = b (φ (algebraMap R C r))
  rw [hφ, a.commutes, b.commutes]

end Compact

private theorem recoverProjection {A B C D E : Scheme.{0}}
    (x : A ≅ B) (y : C ≅ D) (f : B ⟶ E)
    (a b : D ≅ B) (u v : A ≅ C)
    (hu : u.hom ≫ y.hom = x.hom ≫ a.inv)
    (hv : v.hom ≫ y.hom = x.hom ≫ b.inv)
    (h : u.inv ≫ x.hom ≫ f = v.inv ≫ x.hom ≫ f) :
    a.hom ≫ f = b.hom ≫ f := by
  have ha : u.inv ≫ x.hom = y.hom ≫ a.hom := by
    apply (cancel_epi u.hom).mp
    rw [u.hom_inv_id_assoc, ← Category.assoc, hu, Category.assoc, a.inv_hom_id, Category.comp_id]
  have hb : v.inv ≫ x.hom = y.hom ≫ b.hom := by
    apply (cancel_epi v.hom).mp
    rw [v.hom_inv_id_assoc, ← Category.assoc, hv, Category.assoc, b.inv_hom_id, Category.comp_id]
  apply (cancel_epi y.hom).mp
  rwa [← Category.assoc, ← Category.assoc v.inv, ha, hb, Category.assoc, Category.assoc] at h

variable {R : Type} [CommRing R] [Algebra ℂ R] {g n : ℕ}
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n)
    (A : ActualStableLogarithmicFiniteFramesArbitraryBase F)

private abbrev G (T : Type) [CommRing T] [Algebra R T] :=
  cartesianStableFamily F (Spec.algebraMap R T)
private abbrev D (T : Type) [CommRing T] [Algebra R T] :=
  actualStableLogarithmicFramesOfBaseChange F A (Spec.algebraMap R T)

set_option maxRecDepth 7500 in
set_option maxHeartbeats 1900000 in
-- The projection to the original base and the projection to the test base are both used.
/-- There is a uniform logarithmic degree detecting isomorphisms on
all affine scalar extensions of the original complex family. -/
theorem exists_actualStableMarkedIso_uniformDegree (hRange : 2 < 2 * g + n) (m : ℕ) :
    ∃ d, m ≤ d ∧ ∀ (T : Type) [CommRing T] [Algebra R T]
      (H : StableMarkedCurveFamily (Spec (CommRingCat.of T)) g n)
      (B : ActualStableLogarithmicFiniteFramesArbitraryBase H)
      (a b : MarkedFamilyIso H.prestable.projection (G F T).prestable.projection
        H.prestable.marks (G F T).prestable.marks),
      (∀ x ∈ actualStableLogarithmicSectionAlgebra_grade_arbitraryBase (G F T) (D F A T) d,
        actualStableLogarithmicSectionAlgebra_familyIso_arbitraryBase a (D F A T) B x =
          actualStableLogarithmicSectionAlgebra_familyIso_arbitraryBase b (D F A T) B x) →
      a = b := by
  let U := actualStableLogarithmicSectionAlgebra_grade_arbitraryBase F A
  let hF := actualStableComplexLogarithmicProj_affinePositiveCover F A hRange
  let X := actualStableLogarithmicGroundProj_reconstruction_arbitraryBase F A hF
  let : IsProper F.prestable.projection := F.prestable.proper
  let : IsProper (gradedProjToCoefficients U) := by
    unfold U
    rw [← actualStableLogarithmicGroundProj_reconstruction_over_arbitraryBase F A hF]
    infer_instance
  let : CompactSpace (Proj U) :=
    QuasiCompact.compactSpace_of_compactSpace (gradedProjToCoefficients U)
  obtain ⟨d, hd, bound⟩ := uniformBound U m
  refine ⟨d, hd, ?_⟩
  intro T _ _ H B a b hab
  let : Algebra ℂ T := ((algebraMap R T).comp (algebraMap ℂ R)).toAlgebra
  let Y := G F T
  let L := D F A T
  let hY := actualStableComplexLogarithmicProj_affinePositiveCover Y L hRange
  let hH := actualStableComplexLogarithmicProj_affinePositiveCover H B hRange
  let e := actualStableLogarithmicGroundProj_reconstruction_arbitraryBase Y L hY
  let j := actualStableLogarithmicGroundProj_reconstruction_arbitraryBase H B hH
  let f := pullback.fst F.prestable.projection (Spec.algebraMap R T)
  obtain ⟨φ, hφ, hπ⟩ := exists_actualStableMarkedPowerChartMorphism F A T hF hY
  let p := actualStableLogarithmicGroundProj_markedIso_arbitraryBase a L B
  let q := actualStableLogarithmicGroundProj_markedIso_arbitraryBase b L B
  have hc : p.inv ≫ e.hom ≫ f ≫ X.inv = q.inv ≫ e.hom ≫ f ≫ X.inv :=
    bound _ φ hφ hπ
      (actualStableLogarithmicSectionAlgebra_familyIso_arbitraryBase a L B)
      (actualStableLogarithmicSectionAlgebra_familyIso_arbitraryBase b L B)
      (actualStableLogarithmicSectionAlgebra_familyIso_arbitraryBase_mem_grade a L B)
      (actualStableLogarithmicSectionAlgebra_familyIso_arbitraryBase_mem_grade b L B) hab
  have hf : p.inv ≫ e.hom ≫ f = q.inv ≫ e.hom ≫ f := by
    apply (cancel_mono X.inv).mp
    simpa only [Category.assoc] using hc
  apply MarkedFamilyIso.ext_iso
  apply Iso.ext
  apply pullback.hom_ext
  · exact recoverProjection e j f a.iso b.iso p q
      (actualStableLogarithmicGroundProj_markedIso_arbitraryBase_naturality a L B hY hH)
      (actualStableLogarithmicGroundProj_markedIso_arbitraryBase_naturality b L B hY hH) hf
  · exact a.hom_over.trans b.hom_over.symm


/-- One degree of the canonical logarithmic section rings detects marked
isomorphisms on every affine test of the original stable family. -/
theorem exists_actualStableMarkedIso_uniformCanonicalDegree
    (hRange : 2 < 2 * g + n) (m : ℕ) :
    ∃ d, m ≤ d ∧ ∀ (T : Type) [CommRing T] [Algebra R T]
      (H : StableMarkedCurveFamily (Spec (CommRingCat.of T)) g n)
      (a b : MarkedFamilyIso H.prestable.projection (G F T).prestable.projection
        H.prestable.marks (G F T).prestable.marks),
      let L := D F (actualStableLogarithmicFiniteFrames_arbitraryBase F) T
      let B := actualStableLogarithmicFiniteFrames_arbitraryBase H
      (∀ x ∈ actualStableLogarithmicSectionAlgebra_grade_arbitraryBase (G F T) L d,
        actualStableLogarithmicSectionAlgebra_familyIso_arbitraryBase a L B x =
          actualStableLogarithmicSectionAlgebra_familyIso_arbitraryBase b L B x) →
      a = b := by
  obtain ⟨d, hd, h⟩ := exists_actualStableMarkedIso_uniformDegree F
    (actualStableLogarithmicFiniteFrames_arbitraryBase F) hRange m
  refine ⟨d, hd, ?_⟩
  intro T _ _ H a b
  exact h T H (actualStableLogarithmicFiniteFrames_arbitraryBase H) a b

end WP.AlgebraicGeometry.MarkedCurves
