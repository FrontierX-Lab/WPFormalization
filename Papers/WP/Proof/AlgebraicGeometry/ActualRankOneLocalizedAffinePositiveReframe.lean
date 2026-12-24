import Papers.WP.Proof.AlgebraicGeometry.ActualRankOneLocalizedAffinePositiveSections
import Papers.WP.Proof.AlgebraicGeometry.ActualRankOnePowerSectionsReframeNonvanishing
import Papers.WP.Proof.AlgebraicGeometry.ActualRankOneSectionRingTotalIso

/-! Actual positive affine charts in any frames on a principal localization
extend to the original total scheme with its own original frames. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R : Type} [CommRing R] {X Y : Scheme.{0}} {M : X.Modules} {N : Y.Modules} {ι κ : Type}
  (r : R) {q : X ⟶ Spec (CommRingCat.of R)}
  {p : Y ⟶ Spec (CommRingCat.of (Localization.Away r))} {f : Y ⟶ X}
  (H : IsPullback f p q (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away r)))))
  (O : ι → X.Opens) (F : ∀ i, M.over (O i) ≅ SheafOfModules.unit (X.ringCatSheaf.over (O i)))
  (P : κ → Y.Opens) (G : ∀ j, N.over (P j) ≅ SheafOfModules.unit (Y.ringCatSheaf.over (P j)))
  (b : (Scheme.Modules.pullback f).obj M ≅ N) (hO : iSup O = ⊤) (hP : iSup P = ⊤)
  [QuasiCompact q] [IsSeparated q]

private abbrev coeff {Z : Scheme.{0}} {J : Type} {L : Z.Modules} (U : J → Z.Opens)
    (E : ∀ j, L.over (U j) ≅ SheafOfModules.unit (Z.ringCatSheaf.over (U j)))
    (i j : J) : Γ(Z, U i ⊓ U j) := actualOpenFrameTransition U E i j

include H b hO hP

set_option maxHeartbeats 650000 in
-- Comparing the reframe uses the exact inherited affine chart coefficients.
/-- Clear the chart denominator of a section represented in arbitrary
localized frames, preserving affineness and the image of the original point. -/
theorem actualRankOnePowerSections_localization_affineNonvanishing_of_reframe
    {d : ℕ} (s : actualZariskiLinePowerSections P (coeff P G) d)
    (hA : IsAffineOpen (actualZariskiLinePowerSections_nonvanishing P (coeff P G) s))
    (y : Y) (hy : y ∈ actualZariskiLinePowerSections_nonvanishing P (coeff P G) s) :
    ∃ a : actualZariskiLinePowerSections O (coeff O F) d,
      IsAffineOpen (actualZariskiLinePowerSections_nonvanishing O (coeff O F) a) ∧
        f y ∈ actualZariskiLinePowerSections_nonvanishing O (coeff O F) a := by
  let U := fun i => f ⁻¹ᵁ O i
  let V := actualRankOneFrame_pullback O F f b hO
  have hU : iSup U = ⊤ := by rw [← Scheme.Hom.preimage_iSup, hO, Scheme.Hom.preimage_top]
  let t := actualRankOnePowerSections_isoOfSheafIso P G U V (Iso.refl N) hP hU d s
  have ht : actualZariskiLinePowerSections_nonvanishing U (coeff U V) t =
      actualZariskiLinePowerSections_nonvanishing P (coeff P G) s :=
    actualRankOnePowerSections_isoOfSheafIso_nonvanishing P G U V (Iso.refl N) hP hU s
  have hExists : ∃ t : actualZariskiLinePowerSections U (coeff U V) d,
      IsAffineOpen (actualZariskiLinePowerSections_nonvanishing U (coeff U V) t) ∧
      y ∈ actualZariskiLinePowerSections_nonvanishing U (coeff U V) t :=
    ⟨t, ht.symm ▸ hA, ht.symm ▸ hy⟩
  have hT : coeff U V = actualZariskiGluedLine_restrictTransition O (coeff O F) f :=
    actualRankOneFrame_pullback_transition O F f b hO
  rw [hT] at hExists
  obtain ⟨a, ha, hx⟩ := hExists
  exact actualRankOnePowerSections_localization_affineNonvanishing r H O F hO a ha y hx

end WP.AlgebraicGeometry.MarkedCurves
