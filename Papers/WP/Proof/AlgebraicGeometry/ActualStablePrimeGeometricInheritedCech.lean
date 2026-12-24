import Papers.WP.Proof.AlgebraicGeometry.ActualStableLogarithmicArbitraryBasePositiveCoverDescent
import Papers.WP.Proof.AlgebraicGeometry.ActualNodalFramedLineEventualOrderedCech

/-! The original prime-geometric Čech complex agrees with the
inherited logarithmic frames on the actual Cartesian stable family. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.AlgebraicGeometry.AffineH1

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R : Type} [CommRing R] {g n : ℕ}
  (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n)
  (A : ActualStableLogarithmicFiniteFramesArbitraryBase F)
  (z : Spec (CommRingCat.of R))

private abbrev X := F.prestable.curve
private abbrev q := F.prestable.projection
private abbrev O (i : Fin A.size) : (X F).Opens := (A.opens i).val
private abbrev L := actualStableCanonicalLogarithmicLine_arbitraryBase F
private abbrev k := AlgebraicClosure z.asIdeal.ResidueField
private abbrev G := cartesianStableFamily F (actualRankOnePrimeGeometricBase (R := R) z)
private abbrev y := actualRankOnePrimeGeometricGround (q F) z
private abbrev Y := actualRankOnePrimeGeometricCurve (q F) z
private abbrev f := actualRankOnePrimeGeometricFirst (q F) z
private abbrev I := (actualRankOnePrimeGeometric_isPullback (q F) z).isoPullback
private abbrev j := (I F z).inv
private abbrev N := (Scheme.Modules.pullback (f F z)).obj (L F)
private abbrev N' := actualStableCanonicalLogarithmicLine_arbitraryBase (G F z)
private abbrev U (i : Fin A.size) := f F z ⁻¹ᵁ O F A i
private abbrev B := actualRankOneFrame_pullback (O F A) A.frame (f F z) (Iso.refl (N F z)) A.covers

private theorem hCover : iSup (U F A z) = ⊤ :=
  (f F z).iSup_preimage_eq_top A.covers

private theorem hAffine (i : Fin A.size) : IsAffineOpen (U F A z i) := by
  let _ : IsAffineHom (f F z) := MorphismProperty.of_isPullback (P := @IsAffineHom)
    (actualRankOnePrimeGeometric_isPullback (q F) z).flip inferInstance
  exact (A.opens i).property.preimage (f F z)

private theorem j_f : j F z ≫ f F z =
    pullback.fst (q F) (actualRankOnePrimeGeometricBase (R := R) z) :=
  (actualRankOnePrimeGeometric_isPullback (q F) z).isoPullback_inv_fst

private def scalarComparison : (Scheme.Modules.pullback (j F z)).obj (N F z) ≅ N' F z :=
  (Scheme.Modules.pullbackComp (j F z) (f F z)).app (L F) ≪≫
    (Scheme.Modules.pullbackCongr (j_f F z)).app (L F) ≪≫
    actualStableCanonicalLogarithmicLine_baseChangeIso_arbitraryBase F
      (actualRankOnePrimeGeometricBase (R := R) z)

/-- The actual inherited affine logarithmic frames on the genuine
Cartesian stable family at the chosen original geometric prime. -/
def actualStablePrimeGeometricInheritedFrames :
    ActualStableLogarithmicFiniteFramesArbitraryBase (G F z) where
  size := A.size
  opens i := ⟨j F z ⁻¹ᵁ U F A z i, (hAffine F A z i).preimage_of_isIso (j F z)⟩
  covers := (j F z).iSup_preimage_eq_top (hCover F A z)
  frame := actualRankOneFrame_pullback (U F A z) (B F A z) (j F z)
    (scalarComparison F z) (hCover F A z)

private abbrev W := actualStablePrimeGeometricInheritedFrames F A z
private abbrev V (i : Fin A.size) := (W F A z).opens i |>.val
private abbrev v (i k : Fin A.size) : Γ((G F z).prestable.curve, V F A z i ⊓ V F A z k) :=
  actualOpenFrameTransition (V F A z) (W F A z).frame i k

set_option maxHeartbeats 2300000 in
-- Compare the direct geometric atlas with the literal prime-local/closure model.
/-- Positive exactness on the actual direct geometric stable family
in its inherited frames verifies the original recorded geometric
complex. -/
theorem actualStablePrimeGeometricOrderedCech_positiveExact_of_inheritedFrames (d : ℕ)
    (hEx : actualOrderedCechPositiveExact (actualFiniteOrderedCechComplex
      ((affineGroundModuleSheafFunctor (G F z).prestable.projection).obj
        (actualZariskiGluedLine (V F A z) (fun i k => v F A z i k ^ d))) (V F A z))) :
    actualOrderedCechPositiveExact
      (actualRankOnePrimeGeometricOrderedCech (q F) (O F A) A.frame A.covers z d) := by
  apply actualRankOnePrimeGeometricOrderedCech_positiveExact_of_originalFrames
    (q F) (O F A) A.frame A.covers z d (Iso.refl (N F z))
  dsimp only
  let U₀ := U F A z
  let B₀ := B F A z
  let _ : IsProper (y F z) := by
    let _ : IsProper (q F) := F.prestable.proper
    exact MorphismProperty.of_isPullback (P := @IsProper)
      (actualRankOnePrimeGeometric_isPullback (q F) z) inferInstance
  let _ : (Y F z).IsSeparated := ⟨by rw [← terminal.comp_from (y F z)]; infer_instance⟩
  have hComp : j F z ≫ y F z = (G F z).prestable.projection :=
    (actualRankOnePrimeGeometric_isPullback (q F) z).isoPullback_inv_snd
  have H : IsPullback (j F z) (G F z).prestable.projection (y F z)
      (Spec.map (CommRingCat.ofHom (algebraMap (k z) (k z)))) := by
    rw [show Spec.map (CommRingCat.ofHom (algebraMap (k z) (k z))) = 𝟙 _ from Spec.map_id _]
    exact IsPullback.of_horiz_isIso ⟨hComp.trans (Category.comp_id _).symm⟩
  have hCoeff : v F A z =
      actualZariskiGluedLine_restrictTransition U₀
        (fun i k => (actualOpenFrameTransition U₀ B₀ i k : Γ(Y F z, U₀ i ⊓ U₀ k)))
        (j F z) :=
    actualRankOneFrame_pullback_transition U₀ B₀ (j F z) (scalarComparison F z) (hCover F A z)
  apply actualRankOnePowerSections_orderedCech_positiveExact_of_faithfullyFlat H
    U₀ B₀ d (hCover F A z) (hAffine F A z)
  change actualOrderedCechPositiveExact (actualFiniteOrderedCechComplex
    ((affineGroundModuleSheafFunctor (G F z).prestable.projection).obj
      (actualZariskiGluedLine (V F A z)
        (fun i k => actualZariskiGluedLine_restrictTransition U₀
          (fun a b => (actualOpenFrameTransition U₀ B₀ a b : Γ(Y F z, U₀ a ⊓ U₀ b)))
          (j F z) i k ^ d))) (V F A z))
  rw [← hCoeff]
  exact hEx

end WP.AlgebraicGeometry.MarkedCurves
