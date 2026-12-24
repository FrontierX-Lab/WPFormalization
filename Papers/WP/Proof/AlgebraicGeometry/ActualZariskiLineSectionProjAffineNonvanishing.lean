import Papers.WP.Proof.AlgebraicGeometry.ActualZariskiLineSectionProjGlobalEvaluation
import Papers.WP.Proof.AlgebraicGeometry.ActualZariskiLineSectionProjComparison

/-! An affine original nonvanishing open is the actual corresponding
standard open of the section Proj. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace HomogeneousLocalization

namespace WP.AlgebraicGeometry

variable {X : Scheme.{0}} {ι : Type}
  (O : ι → X.Opens) (u : ∀ i j, Γ(X, O i ⊓ O j)) {d : ℕ}
  (s : actualZariskiLinePowerSections O u d)

local notation "A" => actualZariskiLineSectionRing O u
local notation "G" => actualZariskiLineSectionRing_grade O u

private def denominator : A := actualZariskiLineSectionRing_gradeInclusion O u d s
private theorem denominator_mem : denominator O u (d := d) s ∈ G d := ⟨s, rfl⟩
private abbrev W := actualZariskiLinePowerSections_nonvanishing O u (d := d) s
private abbrev C (i : ι) := (⊤ : X.Opens) ⊓ O i
private abbrev J (i j : ι) := (⊤ : X.Opens) ⊓ (O i ⊓ O j)

/-- The global comparison to the true section Proj restricts to the
comparison of each actual nonvanishing open. -/
theorem actualZariskiLineSectionProj_comparison_nonvanishing (hd : 0 < d)
    (hu : ∀ i j, IsUnit (u i j)) (hcover : actualZariskiLineSectionProj_hasPositiveCover O u) :
    (W O u s).ι ≫ actualZariskiLineSectionProj_comparison O u hu hcover =
      actualZariskiLineSectionProj_nonvanishingMap O u (d := d) s hd := by
  apply actualZariskiLineSectionProj_nonvanishing_hom_ext O u (d := d) s
  intro i
  rw [← Category.assoc, Scheme.homOfLE_ι, actualZariskiLineSectionProj_comparison_chart,
    actualZariskiLineSectionProj_nonvanishingMap_chart]

variable [Finite ι]

/-- The actual function ring of an affine original nonvanishing open
gives its isomorphism to the genuine standard Proj open. -/
def actualZariskiLineSectionProj_affineNonvanishingIso (hd : 0 < d)
    (hAffine : ∀ i, IsAffineOpen (C O i))
    (hOverlap : ∀ i j, IsAffineOpen (J O i j)) (hu : ∀ i j, IsUnit (u i j))
    (hW : IsAffineOpen (W O u s)) :
    (W O u s).toScheme ≅ (Proj.basicOpen G (denominator O u (d := d) s)).toScheme :=
  hW.isoSpec ≪≫
    Scheme.Spec.mapIso (actualZariskiLineSectionProj_globalEvalIso O u (d := d) s
      hAffine hOverlap hu).toCommRingCatIso.op ≪≫
    (Proj.basicOpenIsoSpec G (denominator O u (d := d) s) (denominator_mem O u (d := d) s) hd).symm

/-- The isomorphism with the standard open uses the actual evaluation
homomorphism on all the original homogeneous fractions. -/
theorem actualZariskiLineSectionProj_affineNonvanishingIso_ι (hd : 0 < d)
    (hAffine : ∀ i, IsAffineOpen (C O i)) (hOverlap : ∀ i j, IsAffineOpen (J O i j))
    (hu : ∀ i j, IsUnit (u i j)) (hW : IsAffineOpen (W O u s)) :
    (actualZariskiLineSectionProj_affineNonvanishingIso O u (d := d) s hd
      hAffine hOverlap hu hW).hom ≫ (Proj.basicOpen G (denominator O u (d := d) s)).ι =
    (W O u s).toSpecΓ ≫
      Spec.map (CommRingCat.ofHom (actualZariskiLineSectionProj_globalEval O u (d := d) s)) ≫
      Proj.awayι G (denominator O u (d := d) s) (denominator_mem O u (d := d) s) hd := by
  unfold actualZariskiLineSectionProj_affineNonvanishingIso
  simp only [Iso.trans_hom, Category.assoc]
  rfl

/-- On an affine nonvanishing open the original comparison is the
inclusion of its corresponding standard Proj open after the actual isomorphism. -/
theorem actualZariskiLineSectionProj_nonvanishingMap_eq_affineIso (hd : 0 < d)
    (hAffine : ∀ i, IsAffineOpen (C O i)) (hOverlap : ∀ i j, IsAffineOpen (J O i j))
    (hu : ∀ i j, IsUnit (u i j)) (hW : IsAffineOpen (W O u s)) :
    actualZariskiLineSectionProj_nonvanishingMap O u (d := d) s hd =
      (actualZariskiLineSectionProj_affineNonvanishingIso O u (d := d) s hd
        hAffine hOverlap hu hW).hom ≫ (Proj.basicOpen G (denominator O u (d := d) s)).ι := by
  apply actualZariskiLineSectionProj_nonvanishing_hom_ext O u (d := d) s
  intro i
  let V := actualZariskiLinePowerSections_chartOpen O u (d := d) s i
  let h : V ≤ W O u s := le_iSup (actualZariskiLinePowerSections_chartOpen O u (d := d) s) i
  rw [actualZariskiLineSectionProj_nonvanishingMap_chart,
    actualZariskiLineSectionProj_affineNonvanishingIso_ι]
  unfold actualZariskiLineSectionProj_chartMap
  rw [← Scheme.Opens.toSpecΓ_SpecMap_presheaf_map_assoc V _ h, ← Spec.map_comp_assoc]
  apply congrArg (fun f => V.toSpecΓ ≫ Spec.map f ≫ Proj.awayι G
    (denominator O u (d := d) s) (denominator_mem O u (d := d) s) hd)
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro r
  exact (actualZariskiLineSectionProj_globalEval_chart O u (d := d) s r i).symm

end WP.AlgebraicGeometry
