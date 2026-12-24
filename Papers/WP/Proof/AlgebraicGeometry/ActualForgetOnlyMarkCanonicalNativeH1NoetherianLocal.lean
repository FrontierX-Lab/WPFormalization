import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkCanonicalNativeH1FromGeometric
import Papers.WP.Proof.AlgebraicGeometry.ActualStableFamilyFiniteLineAfterLocalCover

/-! A finite relative-line model is chosen from the original Noetherian
local family. Its geometric Čech witness gives native H¹. -/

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
-- Choose the original finite-line model and give the descent proof its geometric witness.
/-- If the inherited geometric closed fibres have eventual Čech exactness,
the original local family's canonical powers have zero native first cohomology. -/
theorem actualForgetOnlyMarkCanonicalPower_nativeH1_zero_of_geometricCech_noetherianLocal
    (hO : iSup O = ⊤) (hAff : ∀ i, IsAffineOpen (O i))
    (hGeom : ∀ (T : Type) [CommRing T] [IsLocalRing T] [Algebra R T]
        [Module.FaithfullyFlat R T],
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
    ∃ n : ℕ, ∀ d : ℕ, n ≤ d →
      Subsingleton (actualNativeAffineModuleCohomology (q F) (power F O A d) 1) := by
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
  exact actualForgetOnlyMarkCanonicalPower_nativeH1_zero_of_geometricCech_on_finiteLine
    F O A hO hAff e he (hGeom T)

end WP.AlgebraicGeometry.MarkedCurves
