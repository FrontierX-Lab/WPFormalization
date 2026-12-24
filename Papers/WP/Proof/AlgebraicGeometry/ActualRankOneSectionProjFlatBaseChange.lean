import Papers.WP.Proof.AlgebraicGeometry.ActualZariskiLineSectionProjInheritedNaturality
import Papers.WP.Proof.AlgebraicGeometry.GradedProjMapComparison
import Papers.WP.Proof.AlgebraicGeometry.ActualRankOneSectionRingFlatBaseChange
import Papers.WP.Proof.AlgebraicGeometry.GradedProjAlgebraEquiv

/-! The projective spectra of the original rank-one power section rings
commute with genuine flat affine base change on the inverse-image frame atlas. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves

section Ground

variable {R : Type} [CommRing R] {X : Scheme.{0}} {ι : Type}
  (q : X ⟶ Spec (CommRingCat.of R)) (O : ι → X.Opens) (u : ∀ i j, Γ(X, O i ⊓ O j))

private def groundRingIso : actualAffineSectionRing q O u ≃+* actualZariskiLineSectionRing O u where
  toFun a := a
  invFun a := a
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

/-- Both ground rings give the same relative Proj of the original section ring. -/
def actualAffineSectionRing_groundProjIso :
    Proj (actualAffineSectionRing_grade q O u) ≅ Proj (actualZariskiLineSectionRing_grade O u) :=
  projectiveIsoOfDegreeAgreement (groundRingIso q O u)
    (fun _ _ => Iff.rfl)

/-- The change of ground ring preserves the original coefficient morphism. -/
theorem actualAffineSectionRing_groundProjIso_toBase :
    (actualAffineSectionRing_groundProjIso q O u).hom ≫
        gradedProjToCoefficients (actualZariskiLineSectionRing_grade O u) ≫
          Spec.map (affineGroundConstantsTop q) =
      gradedProjToCoefficients (actualAffineSectionRing_grade q O u) := by
  unfold actualAffineSectionRing_groundProjIso gradedProjToCoefficients
  rw [Category.assoc (Proj.toSpecZero _), ← Spec.map_comp]
  exact projectiveIsoOfDegreeAgreement_over
    (G := actualAffineSectionRing_grade q O u) (H := actualZariskiLineSectionRing_grade O u)
    (groundRingIso q O u) (fun _ _ => Iff.rfl) _ _ fun _ => rfl

end Ground

variable {R K : Type} [CommRing R] [CommRing K] [Algebra R K] {X Y : Scheme.{0}}
  {q : X ⟶ Spec (CommRingCat.of R)} {p : Y ⟶ Spec (CommRingCat.of K)} {g : Y ⟶ X}
  (H : IsPullback g p q (Spec.map (CommRingCat.ofHom (algebraMap R K))))
  {M : X.Modules} {ι : Type} (O : ι → X.Opens)
  (F : ∀ i, M.over (O i) ≅ SheafOfModules.unit (X.ringCatSheaf.over (O i)))

private abbrev u (i j : ι) : Γ(X, O i ⊓ O j) := actualOpenFrameTransition O F i j
private abbrev O' (i : ι) := g ⁻¹ᵁ O i
private abbrev u' (i j : ι) : Γ(Y, O' (g := g) O i ⊓ O' (g := g) O j) :=
  actualZariskiGluedLine_restrictTransition O (u O F) g i j
private abbrev A := actualAffineSectionRing_grade q O (u O F)
private abbrev B := actualAffineSectionRing_grade p (O' (g := g) O) (u' (g := g) O F)
private abbrev A' (d : ℕ) := (A (q := q) O F d).baseChange K
private abbrev f := Spec.map (CommRingCat.ofHom (algebraMap R K))

variable [Module.Flat R K] [QuasiCompact q] [IsSeparated q]

private def chartProjEquiv (cover : iSup O = ⊤) :
    Proj (A' (q := q) (K := K) O F) ≅ Proj (B (p := p) (g := g) O F) :=
  projectiveIsoOfDegreeAgreement
    (actualRankOneSectionRingFlatBaseChangeEquiv H O F cover).toRingEquiv
    (actualRankOneSectionRingFlatBaseChangeEquiv_mem_grade H O F cover)

/-- The true inherited-frame section Proj is canonically the affine
base change of the original true section Proj. -/
def actualRankOneSectionProjFlatBaseChangeIso (cover : iSup O = ⊤) :
    Proj (B (p := p) (g := g) O F) ≅
      pullback (gradedProjToCoefficients (A (q := q) O F)) (f (R := R) (K := K)) :=
  (chartProjEquiv H O F cover).symm ≪≫
    (gradedProjScalarChange_isPullback_allDegrees (S := K) (A (q := q) O F)).isoPullback

/-- The projective base change respects the original structure map to
the new affine base. -/
theorem actualRankOneSectionProjFlatBaseChangeIso_toBase (cover : iSup O = ⊤) :
    (actualRankOneSectionProjFlatBaseChangeIso H O F cover).hom ≫ pullback.snd _ _ =
      gradedProjToCoefficients (B (p := p) (g := g) O F) := by
  unfold actualRankOneSectionProjFlatBaseChangeIso
  rw [Iso.trans_hom, Iso.symm_hom, Category.assoc, IsPullback.isoPullback_hom_snd]
  have h := gradedProjAlgebraEquiv_over (actualRankOneSectionRingFlatBaseChangeEquiv H O F cover)
    (actualRankOneSectionRingFlatBaseChangeEquiv_mem_grade H O F cover)
  change (chartProjEquiv H O F cover).hom ≫ gradedProjToCoefficients (B (p := p) (g := g) O F) =
    gradedProjToCoefficients (A' (q := q) (K := K) O F) at h
  rw [← h, Iso.inv_hom_id_assoc]

/-- The first projection is the original Proj map of the genuine graded scalar
extension, expressed in the original sections of the new affine family. -/
theorem actualRankOneSectionProjFlatBaseChangeIso_toSource (cover : iSup O = ⊤) :
    (actualRankOneSectionProjFlatBaseChangeIso H O F cover).hom ≫ pullback.fst _ _ =
      (chartProjEquiv H O F cover).inv ≫ gradedProjScalarChange (S := K) (A (q := q) O F) := by
  unfold actualRankOneSectionProjFlatBaseChangeIso
  rw [Iso.trans_hom, Iso.symm_hom, Category.assoc, IsPullback.isoPullback_hom_fst]

section ComparisonNaturality

open scoped TensorProduct

private abbrev rawA := actualZariskiLineSectionRing_grade O (u O F)
private abbrev rawB := actualZariskiLineSectionRing_grade (O' (g := g) O) (u' (g := g) O F)
private abbrev rawMap := actualZariskiLineSectionRing_gradedPullback O (u O F) g

include H

set_option maxHeartbeats 850000 in
-- Flat base change gives the actual spans of original homogeneous coordinates.
/-- For the actual flat inherited frames, the positive pullback sections
generate the irrelevant ideal on the original changed section ring. -/
theorem actualRankOneSectionProjFlatBaseChange_irrelevant (cover : iSup O = ⊤) :
    HomogeneousIdeal.irrelevant (rawB (g := g) O F) ≤
      (HomogeneousIdeal.irrelevant (rawA O F)).map (rawMap (g := g) O F) := by
  apply toIdeal_le_toIdeal_iff.mp
  rw [HomogeneousIdeal.toIdeal_map, HomogeneousIdeal.toIdeal_irrelevant_le]
  intro d hd y hy
  let I := (HomogeneousIdeal.irrelevant (rawA O F)).toIdeal.map (rawMap (g := g) O F).toRingHom
  let e := actualRankOneSectionRingFlatBaseChangeEquiv H O F cover
  let w := e.symm y
  have h : e w = y := e.apply_symm_apply y
  have hw : w ∈ A' (q := q) (K := K) O F d := by
    apply (actualRankOneSectionRingFlatBaseChangeEquiv_mem_grade H O F cover d w).mp
    change e w ∈ B (p := p) (g := g) O F d
    rw [h]
    exact hy
  have hImage (z : K ⊗[R] actualAffineSectionRing q O (u O F))
      (hz : z ∈ (A (q := q) O F d).baseChange K) : e z ∈ I := by
    rw [Submodule.baseChange_eq_span] at hz
    induction hz using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, ha, rfl⟩ := hx
      change actualAffineSectionRing_tensorMap q O (u O F) p g H ((1 : K) ⊗ₜ[R] a) ∈ I
      rw [actualAffineSectionRing_tensorMap_tmul, one_smul]
      exact Ideal.mem_map_of_mem (rawMap (g := g) O F).toRingHom
        (HomogeneousIdeal.mem_irrelevant_of_mem (rawA O F) hd ha)
    | zero => simpa only [map_zero] using I.zero_mem
    | add x y _ _ hx hy => simpa only [map_add] using I.add_mem hx hy
    | smul s x _ hx =>
      rw [map_smul, Algebra.smul_def]
      exact I.mul_mem_left _ hx
  exact h ▸ hImage w hw

set_option maxHeartbeats 900000 in
-- The first projection is the literal ring pullback after identifying the two ground gradings.
/-- The inherited section Proj map is the first projection of the actual
flat base-change comparison, expressed in the original section rings. -/
theorem actualRankOneSectionProjFlatBaseChangeIso_firstProjMap (cover : iSup O = ⊤) :
    (actualAffineSectionRing_groundProjIso p (O' (g := g) O) (u' (g := g) O F)).inv ≫
        (actualRankOneSectionProjFlatBaseChangeIso H O F cover).hom ≫
        pullback.fst _ _ ≫
        (actualAffineSectionRing_groundProjIso q O (u O F)).hom =
      Proj.map (rawMap (g := g) O F)
        (actualRankOneSectionProjFlatBaseChange_irrelevant H O F cover) := by
  rw [← Category.assoc (actualRankOneSectionProjFlatBaseChangeIso H O F cover).hom,
    actualRankOneSectionProjFlatBaseChangeIso_toSource H O F cover]
  unfold chartProjEquiv gradedProjScalarChange actualAffineSectionRing_groundProjIso
  simp only [projectiveIsoOfDegreeAgreement, Category.assoc]
  rw [← Proj.map_comp, ← Proj.map_comp, ← Proj.map_comp]
  apply gradedProjMap_eq
  intro x
  change actualAffineSectionRing_tensorMap q O (u O F) p g H ((1 : K) ⊗ₜ[R] x) =
    actualZariskiLineSectionRing_pullback O (u O F) g x
  rw [actualAffineSectionRing_tensorMap_tmul, one_smul]
  rfl

/-- The actual comparison of the flat-changed curve into its inherited
section Proj commutes with the original projection on total schemes. -/
theorem actualRankOneSectionProjFlatBaseChange_comparison_natural (cover : iSup O = ⊤)
    (hO : actualZariskiLineSectionProj_hasPositiveCover O (u O F)) :
    actualZariskiLineSectionProj_comparison (O' (g := g) O) (u' (g := g) O F)
        (fun i j => (actualOpenFrameTransition O F i j).isUnit.map (g.app (O i ⊓ O j)).hom)
        (actualZariskiLineSectionProj_hasPositiveCover_pullback O (u O F) g hO) ≫
      (actualAffineSectionRing_groundProjIso p (O' (g := g) O) (u' (g := g) O F)).inv ≫
        (actualRankOneSectionProjFlatBaseChangeIso H O F cover).hom ≫
        pullback.fst _ _ ≫
        (actualAffineSectionRing_groundProjIso q O (u O F)).hom =
      g ≫ actualZariskiLineSectionProj_comparison O (u O F)
        (fun i j => (actualOpenFrameTransition O F i j).isUnit) hO := by
  rw [actualRankOneSectionProjFlatBaseChangeIso_firstProjMap H O F cover]
  exact actualZariskiLineSectionProj_comparison_pullback O (u O F) g
    (actualRankOneSectionProjFlatBaseChange_irrelevant H O F cover)
    (fun i j => (actualOpenFrameTransition O F i j).isUnit) hO

end ComparisonNaturality

end WP.AlgebraicGeometry.MarkedCurves
