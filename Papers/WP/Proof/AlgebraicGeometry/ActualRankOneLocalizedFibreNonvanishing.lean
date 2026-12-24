import Papers.WP.Proof.AlgebraicGeometry.ActualRankOnePowerSectionsLocalization

/-! A genuine powered section over an affine localization has a global
numerator with the same nonvanishing on every further original base change. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R K : Type} [CommRing R] [CommRing K] [Algebra R K]
  {X Y Z : Scheme.{0}} {L : X.Modules} {ι : Type}
  (S : Submonoid R) [IsLocalization S K]
  {q : X ⟶ Spec (CommRingCat.of R)} {p : Y ⟶ Spec (CommRingCat.of K)} {f : Y ⟶ X}
  (H : IsPullback f p q (Spec.map (CommRingCat.ofHom (algebraMap R K))))
  (O : ι → X.Opens) (F : ∀ i, L.over (O i) ≅ SheafOfModules.unit (X.ringCatSheaf.over (O i)))
  [QuasiCompact q] [IsSeparated q]

private abbrev u (i j : ι) : Γ(X, O i ⊓ O j) := actualOpenFrameTransition O F i j
private abbrev Q (i : ι) := f ⁻¹ᵁ O i
private abbrev v := actualZariskiGluedLine_restrictTransition O (u O F) f

include H S in
/-- Clearing a denominator on the localized total scheme preserves the
nonvanishing of the same actual section on a further pullback. -/
theorem actualRankOnePowerSections_isLocalization_nonvanishing_after_pullback
    (hO : iSup O = ⊤) (k : Z ⟶ Y) {d : ℕ}
    (s : actualZariskiLinePowerSections (Q (f := f) O) (v (f := f) O F) d) :
    ∃ a : actualZariskiLinePowerSections O (u O F) d,
      actualZariskiLinePowerSections_nonvanishing (fun i => (k ≫ f) ⁻¹ᵁ O i)
          (actualZariskiGluedLine_restrictTransition O (u O F) (k ≫ f))
          (actualZariskiLinePowerSections_pullback O (u O F) (k ≫ f) d a) =
        k ⁻¹ᵁ actualZariskiLinePowerSections_nonvanishing (Q (f := f) O) (v (f := f) O F) s := by
  obtain ⟨a, ha⟩ := actualRankOnePowerSections_isLocalization_nonvanishing_preimage S H O F hO s
  refine ⟨a, ?_⟩
  rw [actualZariskiLinePowerSections_nonvanishing_pullback O (u O F) (k ≫ f) a, ← ha]
  rfl

end WP.AlgebraicGeometry.MarkedCurves
