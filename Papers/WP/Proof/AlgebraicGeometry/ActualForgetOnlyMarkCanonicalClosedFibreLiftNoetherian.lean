import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkCanonicalClosedFibreLiftOnFiniteLine
import Papers.WP.Proof.AlgebraicGeometry.ActualStableFamilyFiniteLineAfterLocalCover

/-! The original canonical powers lift on the Noetherian local closed fibre. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Polynomial
open WP.AlgebraicGeometry WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.ProjectiveH1
open WP.Geometry.Prestable WP.Geometry.RelativeP1
open scoped WP.Geometry.RelativeP1

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R : Type} [CommRing R] [IsLocalRing R] [Algebra ℂ R] {g : ℕ}
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g 1)

private abbrev X := F.prestable.curve
private abbrev q := F.prestable.projection
private abbrev L := actualStableCanonicalModuleLine_arbitraryBase F

variable {m : ℕ} (O : Fin m → (X F).Opens)
    (A : ∀ i, (L F).over (O i) ≅ SheafOfModules.unit ((X F).ringCatSheaf.over (O i)))

private abbrev u (i j : Fin m) : Γ(X F, O i ⊓ O j) := actualOpenFrameTransition O A i j
private abbrev y := Spec.algebraMap R (IsLocalRing.ResidueField R)

set_option maxRecDepth 4300 in
set_option maxHeartbeats 4800000 in
-- The original finite-line cover is obtained over a faithfully flat local extension.
/-- For every original Noetherian local complex base, every sufficiently high
unmarked canonical power section on the original closed fibre lifts. -/
theorem actualForgetOnlyMarkCanonicalPower_lifts_closedFibre_noetherianLocal_of_genusAtLeastTwo
    [IsNoetherianRing R]
    (hRange : 2 < 2 * g) (hO : iSup O = ⊤) (hAff : ∀ i, IsAffineOpen (O i)) :
    ∃ n : ℕ, ∀ d : ℕ, n ≤ d → Function.Surjective
      (actualZariskiLinePowerSections_pullback O (u F O A)
        (pullback.fst (q F) (y (R := R))) d) := by
  let : Algebra ℚ R := ((algebraMap ℂ R).comp (algebraMap ℚ ℂ)).toAlgebra
  obtain ⟨T, hT, b, _, hFlat, f, hfFinite, hf⟩ :=
    exists_actualStableFiniteLine_after_localCover F
  let ρ := (((Spec.preimage b).hom.comp (algebraMap ℚ R)).comp
    (Polynomial.evalRingHom (0 : ℚ)))
  let _ : IsLocalRing T := hT
  let _ : Algebra R T := (Spec.preimage b).hom.toAlgebra
  let _ : Module.FaithfullyFlat R T := hFlat
  have hb : Spec.algebraMap R T = b := Spec.map_preimage b
  have hProjection : ∃ f : pullback (q F) (Spec.algebraMap R T) ⟶ Line ℚ T ρ,
      IsFinite f ∧ f ≫ toBase ℚ T ρ = pullback.snd (q F) (Spec.algebraMap R T) := by
    rw [hb]
    exact ⟨f, hfFinite, hf⟩
  obtain ⟨e, heFinite, he⟩ := hProjection
  let _ : IsFinite e := heFinite
  exact actualForgetOnlyMarkCanonicalPower_lifts_closedFibre_of_finiteLine
    F O A hRange hO hAff e he

end WP.AlgebraicGeometry.MarkedCurves
