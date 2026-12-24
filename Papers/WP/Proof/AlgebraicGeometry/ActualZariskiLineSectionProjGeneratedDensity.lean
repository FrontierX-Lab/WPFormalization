import Papers.WP.Proof.AlgebraicGeometry.ActualZariskiLineSectionProjGeneratedOpen
import Papers.WP.Proof.AlgebraicGeometry.ActualZariskiLineSectionProjAffineSubcover
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant

/-! The actual generated comparison has dense image. For a reduced
original scheme its scheme-theoretic image is the actual section Proj. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory TopologicalSpace HomogeneousLocalization
open WP.AlgebraicGeometry.MarkedCurves

namespace WP.AlgebraicGeometry

variable {X : Scheme.{0}} {ι : Type} [Finite ι]
    (O : ι → X.Opens) (u : ∀ i j, Γ(X, O i ⊓ O j))
    (hAffine : ∀ i, IsAffineOpen ((⊤ : X.Opens) ⊓ O i))
    (hOverlap : ∀ i j, IsAffineOpen ((⊤ : X.Opens) ⊓ (O i ⊓ O j)))
    (hu : ∀ i j, IsUnit (u i j))

private abbrev W := actualZariskiLineSectionProj_generatedOpen O u
private abbrev G := actualZariskiLineSectionRing_grade O u
private abbrev f := actualZariskiLineSectionProj_generatedMap O u hu

include hAffine hOverlap

/-- Every nonempty open of the actual section Proj meets the image of the
literal generated open, even when the comparison is not defined everywhere. -/
theorem actualZariskiLineSectionProj_generatedMap_isDominant : IsDominant (f O u hu) := by
  constructor
  apply dense_iff_inter_open.mpr
  intro V hV hNonempty
  obtain ⟨y, hy⟩ := hNonempty
  obtain ⟨d, hd, s, hs, hle⟩ := actualZariskiLineSectionProj_positive_basis O u
    (V := ⟨V, hV⟩) hy
  obtain ⟨x, hx⟩ := actualZariskiLineSectionProj_nonvanishingNonempty O u hAffine hOverlap hu
    s hd ⟨y, hs⟩
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx
  have hW : x ∈ W O u := Opens.mem_iSup.mpr ⟨(⟨d, ⟨s, hd⟩⟩, i), hi⟩
  let z : W O u := ⟨x, hW⟩
  have hz : z ∈ (W O u).ι ⁻¹ᵁ actualZariskiLinePowerSections_nonvanishing O u s := hx
  rw [← actualZariskiLineSectionProj_generatedMap_preimage O u s hd hu] at hz
  exact ⟨f O u hu z, hle hz, z, rfl⟩

include hu in
/-- The standard affine charts of the original section Proj are reduced
because their coordinate rings are the functions on the original nonvanishing opens. -/
theorem actualZariskiLineSectionProj_isReduced_of_isReduced [IsReduced X] :
    IsReduced (Proj (G O u)) := by
  let C := (Proj.affineOpenCover (G O u)).openCover
  let _ (j : C.I₀) : IsReduced (C.X j) := by
    let n : ℕ := j.1
    let b : G O u n := j.2
    let e := actualZariskiLineSectionRing_gradeEquiv O u n
    let s := e.symm b
    have hb : actualZariskiLineSectionRing_gradeInclusion O u n s = b.val :=
      congrArg Subtype.val (e.apply_symm_apply b)
    let E := actualZariskiLineSectionProj_globalEvalIso O u s hAffine hOverlap hu
    let _ : _root_.IsReduced
        (Away (G O u) (actualZariskiLineSectionRing_gradeInclusion O u n s)) :=
      isReduced_of_injective E.toRingHom E.injective
    change IsReduced (Spec (CommRingCat.of (Away (G O u) b.val)))
    rw [← hb]
    infer_instance
  exact IsReduced.of_openCover _ C

variable {R : Type} [CommRing R] (p : X ⟶ Spec (CommRingCat.of R))

private abbrev a := actualAffineSectionProj_generatedMap O u p hu
private abbrev q := gradedProjToCoefficients (actualAffineSectionRing_grade p O u)

/-- The scheme-theoretic image of the original comparison over the affine
base is its full section Proj when the original source is reduced. -/
theorem actualAffineSectionProj_generatedImage_isIso_of_isReduced [IsReduced X] :
    IsIso (a O u hu p).imageι := by
  let E := actualAffineSectionRing_groundProjIso p O u
  let _ : IsReduced (Proj (G O u)) :=
    actualZariskiLineSectionProj_isReduced_of_isReduced O u hAffine hOverlap hu
  let _ : IsReduced (Proj (actualAffineSectionRing_grade p O u)) :=
    isReduced_of_isOpenImmersion E.hom
  let _ : IsDominant (f O u hu) :=
    actualZariskiLineSectionProj_generatedMap_isDominant O u hAffine hOverlap hu
  let a' := a O u hu p
  let _ : IsDominant a' := inferInstanceAs (IsDominant (f O u hu ≫ E.inv))
  let _ : IsSchemeTheoreticallyDominant a' := IsSchemeTheoreticallyDominant.of_isDominant a'
  change IsIso a'.ker.subschemeι
  exact (Scheme.isIso_subschemeι_iff_eq_bot _).mpr a'.ker_eq_bot

/-- When the proper original source is generated everywhere, the actual
comparison is proper and surjective and its target is universally closed over the base. -/
theorem actualAffineSectionProj_generatedMap_proper_surjective [IsProper p]
    (hW : W O u = ⊤) :
    IsProper (a O u hu p) ∧ Surjective (a O u hu p) ∧ UniversallyClosed (q O u p) := by
  let E := actualAffineSectionRing_groundProjIso p O u
  let _ : IsDominant (f O u hu) :=
    actualZariskiLineSectionProj_generatedMap_isDominant O u hAffine hOverlap hu
  let a' := a O u hu p
  let _ : IsDominant a' := inferInstanceAs (IsDominant (f O u hu ≫ E.inv))
  let _ : IsIso (W O u).ι := by
    rw [hW, ← Scheme.topIso_hom]
    infer_instance
  let _ : IsProper (a' ≫ q O u p) := by
    change IsProper (actualAffineSectionProj_generatedMap O u p hu ≫
      gradedProjToCoefficients (actualAffineSectionRing_grade p O u))
    rw [actualAffineSectionProj_generatedMap_over]
    infer_instance
  let _ : IsSeparated (q O u p) := by unfold q gradedProjToCoefficients; infer_instance
  let _ : IsProper a' := IsProper.of_comp a' (q O u p)
  let _ : Surjective a' := surjective_of_isDominant_of_isClosed_range a'
    a'.isClosedMap.isClosed_range
  exact ⟨inferInstance, inferInstance, UniversallyClosed.of_comp_surjective a' (q O u p)⟩

end WP.AlgebraicGeometry
