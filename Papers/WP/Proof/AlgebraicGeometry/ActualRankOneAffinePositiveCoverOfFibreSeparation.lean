import Papers.WP.Proof.AlgebraicGeometry.ActualStableLogarithmicAffinePositiveCover
import Papers.WP.Proof.AlgebraicGeometry.ActualZariskiLineSectionProjPreimage
import Papers.WP.Proof.AlgebraicGeometry.ActualRelativeFibreFinite
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper

/-! Positive sections that generate and separate the points of each
original fibre supply an affine positive cover of the proper total scheme. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory TopologicalSpace
open WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry

variable {R : Type} [CommRing R] {X : Scheme.{0}} {ι : Type}
  (O : ι → X.Opens) (u : ∀ i j, Γ(X, O i ⊓ O j))
  (q : X ⟶ Spec (CommRingCat.of R)) [IsProper q]

set_option maxHeartbeats 800000 in
-- On the actual section Proj chart the inverse image is the original nonvanishing open.
/-- Positive sections of the actual rank-one line that generate at every
point and distinguish points of each fibre admit affine nonvanishing opens. -/
theorem actualZariskiLineSectionProj_affinePositiveCover_of_fibreSeparation
    (hu : ∀ i j, IsUnit (u i j)) (hCover : actualZariskiLineSectionProj_hasPositiveCover O u)
    (hSep : ∀ x y : X, q x = q y → x ≠ y →
      ∃ (d : ℕ) (_ : 0 < d) (s : actualZariskiLinePowerSections O u d),
        ¬ (x ∈ actualZariskiLinePowerSections_nonvanishing O u s ↔
          y ∈ actualZariskiLinePowerSections_nonvanishing O u s)) :
    ∀ x : X, ∃ (d : ℕ) (_ : 0 < d) (s : actualZariskiLinePowerSections O u d),
      IsAffineOpen (actualZariskiLinePowerSections_nonvanishing O u s) ∧
        x ∈ actualZariskiLinePowerSections_nonvanishing O u s := by
  let G := actualZariskiLineSectionRing_grade O u
  let f := actualZariskiLineSectionProj_comparison O u hu hCover
  let p := gradedProjToCoefficients G ≫ Spec.map (affineGroundConstantsTop q)
  have hOver : f ≫ p = q := by
    change f ≫ gradedProjToCoefficients G ≫
      Spec.map ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ q.appTop) = _
    rw [← Category.assoc, actualZariskiLineSectionProj_comparison_over O u hu hCover,
      Spec.map_comp, ← Category.assoc, ← Scheme.toSpecΓ_naturality, Category.assoc,
      toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]
  let : IsProper (f ≫ p) := hOver.symm ▸ ‹IsProper q›
  let : IsSeparated p := by unfold p gradedProjToCoefficients; infer_instance
  let : IsProper f := IsProper.of_comp f p
  have hi : Function.Injective f := by
    intro x y hxy
    by_contra hn
    have hq : q x = q y := by
      rw [← hOver]
      exact congrArg p hxy
    obtain ⟨d, hd, s, hs⟩ := hSep x y hq hn
    let a := actualZariskiLineSectionRing_gradeInclusion O u d s
    have hW : f ⁻¹ᵁ Proj.basicOpen G a = actualZariskiLinePowerSections_nonvanishing O u s :=
      actualZariskiLineSectionProj_comparison_preimage O u s hd hu hCover
    apply hs
    rw [← hW]
    change f x ∈ Proj.basicOpen G a ↔ f y ∈ Proj.basicOpen G a
    rw [hxy]
  let : LocallyQuasiFinite f := LocallyQuasiFinite.of_injective hi
  let : IsFinite f := IsFinite.of_isProper_of_locallyQuasiFinite f
  intro x
  obtain ⟨d, hd, s, i, hs⟩ := hCover x
  let a := actualZariskiLineSectionRing_gradeInclusion O u d s
  have ha : a ∈ G d := ⟨s, rfl⟩
  refine ⟨d, hd, s, ?_, Opens.mem_iSup.mpr ⟨i, hs⟩⟩
  rw [← actualZariskiLineSectionProj_comparison_preimage O u s hd hu hCover]
  exact (Proj.isAffineOpen_basicOpen G a ha hd).preimage f

namespace MarkedCurves

variable {g n : ℕ} [IsLocallyNoetherian (Spec (CommRingCat.of R))]
  (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n)

private abbrev C := actualStableLogarithmicFiniteFrames F
private abbrev V (i : Fin (C F).size) : F.prestable.curve.Opens := ((C F).opens i).val

/-- The original stable logarithmic line gives the required affine
positive cover once its genuine sections generate and separate its fibres. -/
theorem actualStableLogarithmicFiniteFrameProj_affinePositiveCover_of_fibreSeparation
    (hCover : actualStableLogarithmicFiniteFrameProj_hasPositiveCover F)
    (hSep : ∀ x y : F.prestable.curve, F.prestable.projection x = F.prestable.projection y → x ≠ y →
      ∃ (d : ℕ) (_ : 0 < d) (s : actualStableLogarithmicFinitePowerSections F d),
        ¬ (x ∈ actualStableLogarithmicFiniteNonvanishing F s ↔
          y ∈ actualStableLogarithmicFiniteNonvanishing F s)) :
    actualStableLogarithmicFiniteFrameProj_hasAffinePositiveCover F := by
  let : IsProper F.prestable.projection := F.prestable.proper
  exact actualZariskiLineSectionProj_affinePositiveCover_of_fibreSeparation
    (V F) (fun i j => actualOpenFrameTransition (V F) (C F).frame i j)
    F.prestable.projection (fun i j => (actualOpenFrameTransition (V F) (C F).frame i j).isUnit)
    hCover hSep

end MarkedCurves

end WP.AlgebraicGeometry
