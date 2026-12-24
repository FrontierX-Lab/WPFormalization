import Papers.WP.Proof.External.Classical.ActualInverseLineFrames

/-! Recover the inverse of the degree-one glued positive line on every affine cover. -/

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

variable (L : W.Modules) {ι : Type} (O : ι → W.Opens)
    (F : ∀ i, L.over (O i) ≅ SheafOfModules.unit (W.ringCatSheaf.over (O i)))
    (hO : iSup O = ⊤)

include hO

/-- There is no choice of a new line in using gluing coordinates at degree one. -/
def columnPower_one : L ≅ columnPower L O F 1 := by
  unfold columnPower
  simp only [pow_one]
  exact actualRankOneCoordinatesIso O F hO

/-- Invertible sheaves agree with their double duals. -/
def lineDoubleDualIso : L ≅ lineDual (lineDual L) := by
  let e := columnPower_one L O F hO
  let s := Iso.refl (unit W)
  exact e ≪≫ (lineTwist_unit L O F hO 1).symm ≪≫ homIso W (homIso W e.symm s) s

omit hO in
/-- Both the affine frames of the positive line and the required comparison
with the input inverse line follow from the local frames of that input. -/
theorem HasUnitFrames.inverse_coordinates {I : W.Modules} (hi : HasUnitFrames I) :
    ∃ (P : W → W.Opens) (G : ∀ i, (lineDual I).over (P i) ≅
      SheafOfModules.unit (W.ringCatSheaf.over (P i))), iSup P = ⊤ ∧
        (∀ i, IsAffineOpen (P i)) ∧ Nonempty (I ≅ lineDual (columnPower (lineDual I) P G 1)) := by
  obtain ⟨U, hu, _, ⟨E⟩⟩ := hi.affine_cover
  obtain ⟨P, hp, hv, ⟨G⟩⟩ := hi.dual.affine_cover
  exact ⟨P, G, hp, hv, ⟨lineDoubleDualIso I U E hu ≪≫
    homIso W (columnPower_one (lineDual I) P G hp) (Iso.refl (unit W))⟩⟩

end WP.NefFoundations
