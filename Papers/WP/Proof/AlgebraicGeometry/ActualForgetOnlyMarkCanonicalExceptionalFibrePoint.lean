import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkCanonicalGeneratedCover
import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkBadFibreGeneratedImage

/-! The original exceptional component contracts in the actual geometric fibre over the base. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.AlgebraicGeometry WP.AlgebraicGeometry.CurveGenus WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R K : Type} [CommRing R] [IsNoetherianRing R] [Algebra ℂ R]
    [Field K] [IsAlgClosed K] [CharZero K] {g m n : ℕ}
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g 1)
    (y : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of R))

private abbrev X := F.prestable.curve
private abbrev p := F.prestable.projection
private abbrev C := (cartesianStableFamily F y).prestable.curve
private abbrev q := (cartesianStableFamily F y).prestable.projection
private abbrev L := actualStableCanonicalModuleLine_arbitraryBase F

variable (e : Fin (n + 1) ≃ IrreducibleComponent (C F y)) (j : Fin (n + 1))
    (O : Fin m → (X F).Opens)
    (A : ∀ i, (L F).over (O i) ≅ SheafOfModules.unit ((X F).ringCatSheaf.over (O i)))

private abbrev N := actualIntegralSchemeNormalization (actualReducedCurveComponent (e j))
private abbrev ν := actualIntegralSchemeNormalizationMap (actualReducedCurveComponent (e j)) ≫
  actualReducedCurveComponentι (e j)
private abbrev r := ν F y e j ≫ q F y
private abbrev f := ν F y e j ≫ pullback.fst (p F) y
private abbrev u (i j : Fin m) : Γ(X F, O i ⊓ O j) := actualOpenFrameTransition O A i j
private abbrev W := actualZariskiLineSectionProj_generatedOpen O (u F O A)
private abbrev a := actualAffineSectionProj_generatedMap O (u F O A) (p F)
  (fun i j => (actualOpenFrameTransition O A i j).isUnit)
private abbrev π := (a F O A).imageι ≫
  gradedProjToCoefficients (actualAffineSectionRing_grade (p F) O (u F O A))

set_option maxRecDepth 4300 in
set_option maxHeartbeats 4000000 in
-- Identify the original geometric normalization inside the global generated open.
/-- The genus-zero two-branch component contracts to a unique rational point in
the actual scheme-theoretic image fibre of the original genus-at-least-two family. -/
theorem actualForgetOnlyMarkCanonical_exceptionalFibrePoint
    (hO : iSup O = ⊤) (hAff : ∀ i, IsAffineOpen (O i)) (hRange : 2 < 2 * g)
    (hGenus : Module.finrank K (nativeStructureCohomology (r F y e j) 1) = 0)
    (hBranches :
      letI : IsReduced (C F y) := actualPointedPrestableGeometricFibre_isReduced F.prestable y
      letI : IsNoetherian (C F y) := actualPointedPrestableGeometricFibre_isNoetherian F.prestable y
      letI : IsProper (q F y) := (F.prestable.geometricFibres K y).proper
      Nat.card (originalNormalizedSpecialPoints (q F y) e
        (Fin.elim0 : Fin 0 → (Spec (CommRingCat.of K) ⟶ C F y)) j) = 2) :
    ∃ b : N F y e j ⟶ (W F O A).toScheme, b ≫ (W F O A).ι = f F y e j ∧
      ∃! z : Spec (CommRingCat.of K) ⟶ pullback (π F O A) y,
        r F y e j ≫ z ≫ pullback.fst (π F O A) y = b ≫ (a F O A).toImage ∧
          z ≫ pullback.snd (π F O A) y = 𝟙 _ := by
  have hW : W F O A = ⊤ := actualForgetOnlyMarkCanonical_generatedOpen_eq_top F O A hO hAff hRange
  have hDomain : f F y e j ⁻¹ᵁ W F O A = ⊤ := by rw [hW, Scheme.Hom.preimage_top]
  exact actualForgetOnlyMarkBadFibre_generatedImageFibrePoint F y e j O A
    hO hGenus hBranches hDomain

end WP.AlgebraicGeometry.MarkedCurves
