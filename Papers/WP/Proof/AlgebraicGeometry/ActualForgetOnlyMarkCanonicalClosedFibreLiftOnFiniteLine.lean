import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkBadFibreEventualCech
import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkCanonicalClosedFibreLiftFromGeometric

/-! The actual geometric Čech witness supplies original high power lifts. -/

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

set_option maxRecDepth 5100 in
set_option maxHeartbeats 6900000 in
-- Supply the actual geometric witness on the original finite-line cover.
/-- Every sufficiently high original canonical section on the closed fibre lifts. -/
theorem actualForgetOnlyMarkCanonicalPower_lifts_closedFibre_of_finiteLine
    (hRange : 2 < 2 * g) (hO : iSup O = ⊤) (hAff : ∀ i, IsAffineOpen (O i))
    {T : Type} [CommRing T] [IsLocalRing T] [Algebra R T] [Module.FaithfullyFlat R T]
    {ρ : Polynomial ℚ →+* T} (f : pullback (q F) (Spec.algebraMap R T) ⟶ Line ℚ T ρ)
    [IsFinite f] (hf : f ≫ toBase ℚ T ρ = pullback.snd (q F) (Spec.algebraMap R T)) :
    ∃ n : ℕ, ∀ d : ℕ, n ≤ d → Function.Surjective
      (actualZariskiLinePowerSections_pullback O (u F O A)
        (pullback.fst (q F) (y (R := R))) d) := by
  apply actualForgetOnlyMarkCanonicalPower_lifts_closedFibre_of_geometricCech_on_finiteLine
    F O A hO hAff f hf
  let b := Spec.algebraMap R T
  let G := cartesianStableFamily F b
  let v := pullback.fst (q F) b
  let k := IsLocalRing.ResidueField T
  let K := AlgebraicClosure k
  let t := Spec.algebraMap T k
  let l := Spec.algebraMap k K
  let h := l ≫ t
  let τ : ℂ →+* k := (IsLocalRing.residue T).comp ((algebraMap R T).comp (algebraMap ℂ R))
  let _ : CharZero K := charZero_of_injective_ringHom ((algebraMap k K).comp τ).injective
  let _ : IsAffineHom v := MorphismProperty.pullback_fst _ _ (inferInstance : IsAffineHom b)
  let V (i : Fin m) := v ⁻¹ᵁ O i
  have hV : iSup V = ⊤ := v.iSup_preimage_eq_top hO
  have hAffV (i : Fin m) : IsAffineOpen (V i) := (hAff i).preimage v
  let β := actualStableCanonicalModuleLine_baseChangeIso_arbitraryBase F b
  let B := actualRankOneFrame_pullback O A v β hO
  exact actualForgetOnlyMarkFibre_eventualCech G h V B hV hAffV hRange

end WP.AlgebraicGeometry.MarkedCurves
