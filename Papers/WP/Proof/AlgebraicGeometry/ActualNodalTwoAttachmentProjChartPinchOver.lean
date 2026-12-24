import Papers.WP.Proof.AlgebraicGeometry.ActualNodalTwoAttachmentProjChartPinch
import Papers.WP.Proof.AlgebraicGeometry.ActualSectionProjStandardOpenGround
import Papers.WP.Proof.AlgebraicGeometry.ActualNodalTwoAttachmentPinchCommonResidue
import Papers.WP.Proof.AlgebraicGeometry.ActualRationalOpenSectionPointSpec

/-! The actual standard section Proj chart is its actual affine pinching over the original field. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.AlgebraicGeometry.CurveGenus WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of K))
    [IsReduced X] [IsNoetherian X] [LocallyOfFiniteType q]
    {ι : Type} [Finite ι] (O : ι → X.Opens) (u : ∀ i j, Γ(X, O i ⊓ O j))
    {n : ℕ} (s : actualZariskiLinePowerSections O u n)

private abbrev U := actualZariskiLinePowerSections_nonvanishing O u s
private abbrev elem := actualZariskiLineSectionRing_gradeInclusion O u n s
private abbrev G := actualZariskiLineSectionRing_grade O u
private abbrev ν := (actualGenericStalkCoproductMap X).fromNormalization
private abbrev i := actualNodalSingularι q
private abbrev a := pullback.fst (ν (X := X)) (i q)
private abbrev b := pullback.snd (ν (X := X)) (i q)
private abbrev normalized : CommRingCat := Γ(_, (ν (X := X)) ⁻¹ᵁ U O u s)
private abbrev singular : CommRingCat := Γ(_, (i q) ⁻¹ᵁ U O u s)
private abbrev branches : CommRingCat := Γ(_, (a q ≫ ν (X := X)) ⁻¹ᵁ U O u s)
private abbrev restrictBranch :=
  (a q).appLE ((ν (X := X)) ⁻¹ᵁ U O u s) ((a q ≫ ν (X := X)) ⁻¹ᵁ U O u s) le_rfl
private abbrev restrictOrigin := (b q).appLE ((i q) ⁻¹ᵁ U O u s)
  ((a q ≫ ν (X := X)) ⁻¹ᵁ U O u s) (by rw [pullback.condition]; exact le_rfl)
private abbrev base := gradedProjToCoefficients (G O u) ≫ Spec.map (affineGroundConstantsTop q)

variable {B : Type} [CommRing B] [Algebra K B] (f g : B →ₐ[K] K)
    (N : normalized O u s ≃+* K × B) (D : singular q O u s ≃+* K × K)
    (E : branches q O u s ≃+* (K × K) × (K × K))
    (hN : ∀ r, E (restrictBranch q O u s r) =
      (((N r).1, f (N r).2), ((N r).1, g (N r).2)))
    (hD : ∀ r, E (restrictOrigin q O u s r) = (((D r).1, (D r).1), ((D r).2, (D r).2)))

set_option maxRecDepth 4500 in
set_option maxHeartbeats 5900000 in
-- Compare the two actual coordinate maps on ground constants via global evaluation.
/-- The actual original pinching chart identifies both original field projections. -/
theorem actualNodalTwoAttachmentProjChartPinch_over
    (h : AtWorstNodal q) (hn : 0 < n)
    (hAff : ∀ i, IsAffineOpen ((⊤ : X.Opens) ⊓ O i))
    (hOverlap : ∀ i j, IsAffineOpen ((⊤ : X.Opens) ⊓ (O i ⊓ O j)))
    (hu : ∀ i j, IsUnit (u i j))
    (hGround : ∀ k : K,
      (N ((ν (X := X)).app (U O u s) (openGroundConstants q (U O u s) k))).2 = algebraMap K B k) :
    (actualNodalTwoAttachmentProjChartPinch q O u s f g N D E hN hD h hn hAff hOverlap hu).hom ≫
        Spec.algebraMap K (f.equalizer g) =
      (Proj.basicOpen (G O u) (elem O u s)).ι ≫ base q O u := by
  let W := Proj.basicOpen (G O u) (elem O u s)
  let M := actualNodalTwoAttachmentProjChartPinch q O u s f g N D E hN hD h hn hAff hOverlap hu
  let ψ := actualZariskiLineSectionProj_globalEval O u s
  let P := actualNodalTwoAttachmentSectionPinch q (U O u s) f g N D E hN hD h
  let eMem : elem O u s ∈ G O u n := ⟨s, rfl⟩
  have hM : M.inv ≫ W.ι = Spec.map (CommRingCat.ofHom P.toRingHom) ≫
      Spec.map (CommRingCat.ofHom ψ) ≫ Proj.awayι (G O u) (elem O u s) eMem hn := by
    rw [← Spec.map_comp_assoc]
    rfl
  apply (cancel_epi M.inv).mp
  rw [Iso.inv_hom_id_assoc, ← Category.assoc M.inv W.ι, hM]
  simp only [Category.assoc]
  rw [actualSectionProjStandardOpen_eval_over q O u s hn, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  exact RingHom.ext fun k => (Subtype.ext (hGround k)).symm

set_option maxRecDepth 4200 in
set_option maxHeartbeats 4850000 in
-- The original two chart maps read the same original scalar on each local section.
/-- An original rational point whose evaluations read the exceptional constant maps to the
actual pinched origin under the genuine section Proj comparison. -/
theorem actualNodalTwoAttachmentProjChartPinch_rationalPoint
    (h : AtWorstNodal q) (hn : 0 < n)
    (hAff : ∀ i, IsAffineOpen ((⊤ : X.Opens) ⊓ O i))
    (hOverlap : ∀ i j, IsAffineOpen ((⊤ : X.Opens) ⊓ (O i ⊓ O j)))
    (hu : ∀ i j, IsUnit (u i j))
    (w : Spec (CommRingCat.of K) ⟶ (U O u s).toScheme)
    (hW : ∀ z : Γ(X, U O u s), actualRationalOpenSectionEvaluation (U O u s) w z =
      (N ((ν (X := X)).app (U O u s) z)).1) :
    w ≫ actualZariskiLineSectionProj_nonvanishingMap O u s hn =
      Spec.map (CommRingCat.ofHom (f.comp (f.equalizer g).val).toRingHom) ≫
        (actualNodalTwoAttachmentProjChartPinch q O u s f g N D E hN hD h hn hAff hOverlap hu).inv ≫
          (Proj.basicOpen (G O u) (elem O u s)).ι := by
  let W := Proj.basicOpen (G O u) (elem O u s)
  let M := actualNodalTwoAttachmentProjChartPinch q O u s f g N D E hN hD h hn hAff hOverlap hu
  let ψ := actualZariskiLineSectionProj_globalEval O u s
  let P := actualNodalTwoAttachmentSectionPinch q (U O u s) f g N D E hN hD h
  let eMem : elem O u s ∈ G O u n := ⟨s, rfl⟩
  let z := Spec.map (CommRingCat.ofHom (f.comp (f.equalizer g).val).toRingHom)
  have hM : M.inv ≫ W.ι = Spec.map (CommRingCat.ofHom P.toRingHom) ≫
      Spec.map (CommRingCat.ofHom ψ) ≫ Proj.awayι (G O u) (elem O u s) eMem hn := by
    rw [← Spec.map_comp_assoc]
    rfl
  have hz : z ≫ Spec.map (CommRingCat.ofHom P.toRingHom) = w ≫ (U O u s).toSpecΓ := by
    rw [← actualRationalOpenSectionEvaluation_spec]
    dsimp only [z]
    rw [← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    exact (actualNodalTwoAttachmentSectionPinch_commonResidue q (U O u s) f g N D E hN hD h x).trans
      (hW x).symm
  rw [← actualSectionProjStandardOpen_eval_eq_nonvanishingMap O u s hn]
  change w ≫ (U O u s).toSpecΓ ≫ Spec.map (CommRingCat.ofHom ψ) ≫ _ = z ≫ M.inv ≫ W.ι
  rw [hM, ← Category.assoc z, hz, Category.assoc]

end WP.AlgebraicGeometry.MarkedCurves
