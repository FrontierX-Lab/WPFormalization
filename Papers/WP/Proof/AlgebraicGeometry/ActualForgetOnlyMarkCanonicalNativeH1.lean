import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkBadFibreEventualCech
import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkCanonicalNativeH1NoetherianLocal

/-! Eventual vanishing for the original unmarked canonical powers
on the original marked family over a local complex base. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Polynomial
open WP.AlgebraicGeometry WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.ProjectiveH1
open WP.Geometry.Prestable WP.Geometry.RelativeP1
open scoped WP.Geometry.RelativeP1

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R : Type} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [Algebra ℂ R] {g : ℕ}
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g 1)

private abbrev X := F.prestable.curve
private abbrev q := F.prestable.projection
private abbrev L := actualStableCanonicalModuleLine_arbitraryBase F

variable {m : ℕ} (O : Fin m → (X F).Opens)
    (A : ∀ i, (L F).over (O i) ≅ SheafOfModules.unit ((X F).ringCatSheaf.over (O i)))

private abbrev u (i j : Fin m) : Γ(X F, O i ⊓ O j) := actualOpenFrameTransition O A i j
private abbrev power (d : ℕ) := actualZariskiGluedLine O (fun i k => u F O A i k ^ d)

set_option maxRecDepth 4300 in
set_option maxHeartbeats 4800000 in
-- The finite-line proof uses the actual algebraic closure of the intermediate residue field.
/-- For every original Noetherian local complex base, all sufficiently high unmarked
canonical powers of the original one-marked family have zero native H¹. -/
theorem actualForgetOnlyMarkCanonicalPower_nativeH1_zero_of_genusAtLeastTwo
    (hRange : 2 < 2 * g) (hO : iSup O = ⊤) (hAff : ∀ i, IsAffineOpen (O i)) :
    ∃ n : ℕ, ∀ d : ℕ, n ≤ d →
      Subsingleton (actualNativeAffineModuleCohomology (q F) (power F O A d) 1) := by
  apply actualForgetOnlyMarkCanonicalPower_nativeH1_zero_of_geometricCech_noetherianLocal
    F O A hO hAff
  intro T hT hLocal hRt hFlat
  let b' := Spec.algebraMap R T
  let G := cartesianStableFamily F b'
  let v := pullback.fst (q F) b'
  let k := IsLocalRing.ResidueField T
  let K := AlgebraicClosure k
  let t := Spec.algebraMap k K ≫ Spec.algebraMap T k
  let τ : ℂ →+* k := (IsLocalRing.residue T).comp ((algebraMap R T).comp (algebraMap ℂ R))
  let _ : CharZero K := charZero_of_injective_ringHom ((algebraMap k K).comp τ).injective
  let _ : IsAffineHom v := MorphismProperty.pullback_fst _ _ (inferInstance : IsAffineHom b')
  let V (i : Fin m) := v ⁻¹ᵁ O i
  have hV : iSup V = ⊤ := v.iSup_preimage_eq_top hO
  have hAffV (i : Fin m) : IsAffineOpen (V i) := (hAff i).preimage v
  let β := actualStableCanonicalModuleLine_baseChangeIso_arbitraryBase F b'
  let B := actualRankOneFrame_pullback O A v β hO
  exact actualForgetOnlyMarkFibre_eventualCech G t V B hV hAffV hRange

end WP.AlgebraicGeometry.MarkedCurves
