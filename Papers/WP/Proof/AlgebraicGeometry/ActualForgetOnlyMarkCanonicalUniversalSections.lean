import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkBadFibreEventualCech
import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkResidueNativeH1FromGeometric
import Papers.WP.Proof.AlgebraicGeometry.ActualRankOnePowerUniversalSectionsAfterFiniteLine
import Papers.WP.Proof.AlgebraicGeometry.ActualStableFamilyFiniteLineAfterLocalCover

/-! High powers of the original unmarked canonical line have universal sections. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace Polynomial
open WP.AlgebraicGeometry WP.Geometry.Prestable WP.Geometry.RelativeP1
open scoped WP.Geometry.RelativeP1

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R : Type} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [Algebra ℂ R]
    {g m : ℕ} (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g 1)

private abbrev X := F.prestable.curve
private abbrev q := F.prestable.projection
private abbrev L := actualStableCanonicalModuleLine_arbitraryBase F

variable (O : Fin m → (X F).Opens)
    (A : ∀ i, (L F).over (O i) ≅ SheafOfModules.unit ((X F).ringCatSheaf.over (O i)))

private abbrev u (i j : Fin m) : Γ(X F, O i ⊓ O j) := actualOpenFrameTransition O A i j
private abbrev P (d : ℕ) := actualZariskiGluedLine O (fun i j => u F O A i j ^ d)

set_option maxRecDepth 5400 in
set_option maxHeartbeats 7600000 in
-- Choose the actual proper family's finite line and the actual geometric residue field.
/-- On the original Noetherian local base, the same sufficiently high
canonical sections are flat and commute with every affine scalar extension. -/
theorem actualForgetOnlyMarkCanonicalPower_universalSections_of_genusAtLeastTwo
    (hRange : 2 < 2 * g) (hO : iSup O = ⊤) (hAff : ∀ i, IsAffineOpen (O i)) :
    ∃ n : ℕ, ∀ d : ℕ, n ≤ d →
      Module.Flat R (((affineGroundModuleSheafFunctor (q F)).obj (P F O A d)).obj.obj (op ⊤)) ∧
      ∀ (S : Type) [CommRing S] [Algebra R S] (Z : Scheme.{0}) (a : Z ⟶ X F)
        (p : Z ⟶ Spec (CommRingCat.of S)) (H : IsPullback a p (q F) (Spec.algebraMap R S))
        (M : Z.Modules) (e : (Scheme.Modules.pullback a).obj (P F O A d) ≅ M),
        Function.Bijective (actualGroundPullbackSectionTensor (q F) p a H.w
          (P F O A d) M e.hom ⊤) := by
  let : Algebra ℚ R := ((algebraMap ℂ R).comp (algebraMap ℚ ℂ)).toAlgebra
  let _ : IsProper (q F) := F.prestable.proper
  let _ : Flat (q F) := F.prestable.flat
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
  obtain ⟨n, hn⟩ := actualForgetOnlyMarkCanonicalPower_residueNativeH1_of_geometricCech
    (T := T) F O A hO hAff (by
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
    exact actualForgetOnlyMarkFibre_eventualCech G t V B hV hAffV hRange)
  refine ⟨n, fun d hd => ⟨?_, ?_⟩⟩
  · let t := Spec.algebraMap R R
    let H := IsPullback.of_hasPullback (q F) t
    exact (actualRankOnePowerSections_universal_after_finiteLine (q F) O A hO d e he (hn d hd)
      _ _ H _ (Iso.refl _)).1
  · intro S _ _ Z a p H M e'
    exact (actualRankOnePowerSections_universal_after_finiteLine (q F) O A hO d e he (hn d hd)
      a p H M e').2

end WP.AlgebraicGeometry.MarkedCurves
