import Papers.WP.Proof.AlgebraicGeometry.ActualRankOnePowerQuotientLiftAfterFiniteLine
import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkResidueNativeH1FromGeometric

/-! The finite-line descent of original canonical power lifts uses the
actual ordered Čech complex of the original geometric fibre. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Polynomial
open WP.AlgebraicGeometry WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.ProjectiveH1
open WP.Geometry.Prestable WP.Geometry.RelativeP1
open scoped WP.Geometry.RelativeP1

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R : Type} [CommRing R] [IsLocalRing R] {g : ℕ}
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g 1)

private abbrev X := F.prestable.curve
private abbrev q := F.prestable.projection
private abbrev L := actualStableCanonicalModuleLine_arbitraryBase F

variable {m : ℕ} (O : Fin m → (X F).Opens)
    (A : ∀ i, (L F).over (O i) ≅ SheafOfModules.unit ((X F).ringCatSheaf.over (O i)))

private abbrev u (i j : Fin m) : Γ(X F, O i ⊓ O j) := actualOpenFrameTransition O A i j
private abbrev y := Spec.algebraMap R (IsLocalRing.ResidueField R)

set_option maxRecDepth 5600 in
set_option maxHeartbeats 9200000 in
-- Construct the finite-line cover from the original marked family.
/-- A finite relative line over a faithfully flat local extension supplies the
original closed-fibre power lifts once the actual geometric Čech witness is known. -/
theorem actualForgetOnlyMarkCanonicalPower_lifts_closedFibre_of_geometricCech_on_finiteLine
    (hO : iSup O = ⊤) (hAff : ∀ i, IsAffineOpen (O i))
    {T : Type} [CommRing T] [IsLocalRing T] [Algebra R T] [Module.FaithfullyFlat R T]
    {ρ : Polynomial ℚ →+* T} (f : pullback (q F) (Spec.algebraMap R T) ⟶ Line ℚ T ρ)
    [IsFinite f] (hf : f ≫ toBase ℚ T ρ = pullback.snd (q F) (Spec.algebraMap R T))
    (hGeom :
      let b := Spec.algebraMap R T
      let G := cartesianStableFamily F b
      let v := pullback.fst (q F) b
      let V (i : Fin m) := v ⁻¹ᵁ O i
      let β := actualStableCanonicalModuleLine_baseChangeIso_arbitraryBase F b
      let B := actualRankOneFrame_pullback O A v β hO
      let k := IsLocalRing.ResidueField T
      let h := Spec.algebraMap k (AlgebraicClosure k) ≫ Spec.algebraMap T k
      let j := pullback.fst (q G) h
      let U (i : Fin m) := j ⁻¹ᵁ V i
      ∃ n : ℕ, ∀ d : ℕ, n ≤ d → actualOrderedCechPositiveExact
        (actualFiniteOrderedCechComplex
          ((affineGroundModuleSheafFunctor (pullback.snd (q G) h)).obj
            (actualZariskiGluedLine U (fun i j' =>
              actualZariskiGluedLine_restrictTransition V (u G V B) j i j' ^ d))) U)) :
    ∃ n : ℕ, ∀ d : ℕ, n ≤ d → Function.Surjective
      (actualZariskiLinePowerSections_pullback O (u F O A)
        (pullback.fst (q F) (y (R := R))) d) := by
  let _ : IsProper (q F) := F.prestable.proper
  let _ : Flat (q F) := F.prestable.flat
  obtain ⟨a, ha⟩ := actualForgetOnlyMarkCanonicalPower_residueNativeH1_of_geometricCech
    (T := T) F O A hO hAff hGeom
  refine ⟨a, fun d hd => ?_⟩
  let r := y (R := R)
  exact actualRankOnePowerSections_liftQuotient_after_finiteLine (q F) O A hO d f hf (ha d hd)
    (IsLocalRing.residue_surjective (R := R)) (pullback.fst (q F) r) (pullback.snd (q F) r)
    (IsPullback.of_hasPullback (q F) r)

end WP.AlgebraicGeometry.MarkedCurves
