import Papers.WP.Proof.External.Classical.ActualMixedFlagFromFourDivisors
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineOpenModuleLocalization

/-! Construct the actual ideal of a section of the dual to a locally framed line. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.AlgebraicGeometry WP.AlgebraicGeometry.MarkedCurves
open WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.ProjectiveH1
open WP.AlgebraicGeometry.CurveGenus WP.Geometry.SectionConormal
open WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.Pullback

namespace WP.NefFoundations

open NativeCuts


variable {K : Type} [Field K] {A : Type} [CommRing A] [Algebra ℝ A]
    {W : Scheme.{0}} {q : W ⟶ Spec (CommRingCat.of K)}

open WP.Geometry.ModuleHomSheaf.LineFrame

variable {L : W.Modules}

/-- Local frames imply quasicoherence on the original scheme. -/
theorem HasUnitFrames.quasicoherent (hl : HasUnitFrames L) : L.IsQuasicoherent := by
  obtain ⟨O, hO, _, ⟨F⟩⟩ := hl.affine_cover
  let u (i j : W) : Γ(W, O i ⊓ O j) := (actualOpenFrameTransition O F i j).val
  let _ : (actualZariskiGluedLine O u).IsLocallyFree := actualZariskiGluedLine_locallyFree O u
    (actualOpenFrameTransition_diagonal O F)
    (fun i j k => actualOpenFrameTransition_cocycle O F i j k inf_le_left
      (inf_le_right.trans inf_le_left) (inf_le_right.trans inf_le_right)) hO
  exact (SheafOfModules.isQuasicoherent _).prop_of_iso (actualRankOneCoordinatesIso O F hO).symm
    (inferInstance : (actualZariskiGluedLine O u).IsQuasicoherent)

variable (s : L ⟶ unit W)

/-- The ordinary image ideal on an affine open. -/
def sectionImage (U : W.Opens) : Ideal Γ(W, U) :=
  LinearMap.range (s.val.app (op U)).hom

/-- Localizing the image of a section gives the image on the principal open. -/
theorem sectionImage_localization [L.IsQuasicoherent] (U : W.affineOpens) (a : Γ(W, U.val)) :
    (sectionImage s U.val).map (openCoefficientRestriction (W.basicOpen_le a)) =
      sectionImage s (W.basicOpen a) := by
  let V := W.basicOpen a
  let h := W.basicOpen_le a
  let f := (homOfLE h).op
  let r := openCoefficientRestriction h
  apply le_antisymm
  · apply Ideal.map_le_iff_le_comap.mpr
    rintro _ ⟨x, rfl⟩
    exact ⟨L.val.map f x, PresheafOfModules.naturality_apply s.val f x⟩
  rintro _ ⟨y, rfl⟩
  let _ := Module.compHom Γ(L, V) r
  let _ : IsLocalizedModule.Away a (actualAffineModuleRestriction L V h) :=
    actualAffineOpenModule_basicOpenLocalization U.property L a
  obtain ⟨n, x, hx⟩ := IsLocalizedModule.Away.surj (actualAffineModuleRestriction L V h) a y
  let _ := r.toAlgebra
  let _ : IsLocalization.Away a Γ(W, V) := U.property.isLocalization_basicOpen a
  have hu : IsUnit (r (a ^ n)) := by
    rw [map_pow]
    exact (IsLocalization.Away.algebraMap_isUnit (S := Γ(W, V)) a).pow n
  apply (Ideal.mul_unit_mem_iff_mem _ hu).mp
  rw [mul_comm]
  have he : r (a ^ n) • y = L.val.map f x := hx
  have hxy := PresheafOfModules.naturality_apply s.val f x
  change (s.val.app (op V)).hom (L.val.map f x) = r ((s.val.app (op U)).hom x) at hxy
  rw [← he, map_smul] at hxy
  change r (a ^ n) • (s.val.app (op V)).hom y ∈ _
  rw [hxy]
  exact Ideal.mem_map_of_mem r (show (s.val.app (op U)).hom x ∈ sectionImage s U.val from ⟨x, rfl⟩)

/-- The closed subscheme ideal is constructed without a choice of coordinates. -/
def inverseSectionIdeal (hl : HasUnitFrames L) : W.IdealSheafData := by
  let _ := hl.quasicoherent
  exact {
    ideal := fun U => sectionImage s U.val
    map_ideal_basicOpen := sectionImage_localization s }

end WP.NefFoundations
