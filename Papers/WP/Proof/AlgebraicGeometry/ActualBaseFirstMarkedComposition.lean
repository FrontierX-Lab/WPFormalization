import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteStageDisjointSections
import Papers.WP.Proof.AlgebraicGeometry.StableMarkedFamilyCartesian
import Papers.WP.Proof.AlgebraicGeometry.PointedPrestableCartesian

/-! Actual marked sections under the same Cartesian composition used for the relative models. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves

variable {S T Z X : Scheme.{0}} (b : T ⟶ S) (u : Z ⟶ T) (p : X ⟶ S)
  (s : S ⟶ X) (hs : s ≫ p = 𝟙 S)

/-- The original marked section commutes with pasting the two actual pullbacks. -/
private theorem actualScalarSection_paste :
    actualScalarSection u (pullback.fst b p)
      (actualScalarSection b p s hs) (actualScalarSection_fst b p s hs) ≫
        (pullbackRightPullbackFstIso b p u).hom =
      actualScalarSection (u ≫ b) p s hs := by
  apply pullback.hom_ext
  · rw [Category.assoc, pullbackRightPullbackFstIso_hom_fst,
      actualScalarSection_fst, actualScalarSection_fst]
  · rw [Category.assoc, pullbackRightPullbackFstIso_hom_snd,
      actualScalarSection_snd_assoc, actualScalarSection_snd,
      actualScalarSection_snd, Category.assoc]

/-- The canonical composition comparison expressed by the literal shown base map. -/
def actualBaseFirstPastedIso (w : Z ⟶ S) (h : u ≫ b = w) :
    pullback u (pullback.fst b p) ≅ pullback w p :=
  pullbackRightPullbackFstIso b p u ≪≫ pullback.congrHom h rfl

@[reassoc]
theorem actualBaseFirstPastedIso_fst (w : Z ⟶ S) (h : u ≫ b = w) :
    (actualBaseFirstPastedIso b u p w h).hom ≫ pullback.fst w p =
      pullback.fst u (pullback.fst b p) := by
  subst w
  simp [actualBaseFirstPastedIso, pullback.congrHom]

theorem actualBaseFirstPastedIso_mark (w : Z ⟶ S) (h : u ≫ b = w) :
    actualScalarSection u (pullback.fst b p)
      (actualScalarSection b p s hs) (actualScalarSection_fst b p s hs) ≫
        (actualBaseFirstPastedIso b u p w h).hom = actualScalarSection w p s hs := by
  subst w
  rw [actualBaseFirstPastedIso, Iso.trans_hom, ← Category.assoc, actualScalarSection_paste]
  simp [pullback.congrHom]

variable {g n : ℕ} (F : StableMarkedCurveFamily S g n)

/-- The actual base-first diagram represents the same original Cartesian stable family. -/
abbrev actualBaseFirstStableFamilyIso :
    pullback b F.prestable.projection ≅ (cartesianStableFamily F b).prestable.curve :=
  pullbackSymmetry b F.prestable.projection

@[reassoc (attr := simp)]
theorem actualBaseFirstStableFamilyIso_over :
    (actualBaseFirstStableFamilyIso b F).hom ≫ (cartesianStableFamily F b).prestable.projection =
      pullback.fst b F.prestable.projection :=
  pullbackSymmetry_hom_comp_snd b F.prestable.projection

theorem actualBaseFirstStableFamilyIso_mark (i : Fin n) :
    actualScalarSection b F.prestable.projection (F.prestable.marks i) (F.prestable.section_eq i) ≫
      (actualBaseFirstStableFamilyIso b F).hom = (cartesianStableFamily F b).prestable.marks i := by
  apply pullback.hom_ext
  · rw [Category.assoc, pullbackSymmetry_hom_comp_fst, actualScalarSection_snd]
    exact (cartesianMarks_fst _ _ _ F.prestable.section_eq i).symm
  · rw [Category.assoc, pullbackSymmetry_hom_comp_snd, actualScalarSection_fst]
    exact ((cartesianStableFamily F b).prestable.section_eq i).symm

end WP.AlgebraicGeometry.MarkedCurves
