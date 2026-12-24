import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkFibreNormalizedCanonicalSectionsFinite
import Papers.WP.Proof.AlgebraicGeometry.ActualNormalizedPositiveCanonicalConductorZero
import Papers.WP.Proof.AlgebraicGeometry.ActualNodalFramedLineEventualOrderedCech

/-! Eventual positive Čech exactness on the original geometric fibres
whose canonical power has positive degree on every normalized component. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.AlgebraicGeometry WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.CurveGenus
open WP.Geometry.Prestable WP.Geometry.GroundSections WP.Geometry.SectionConormal

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R K : Type} [CommRing R] [Field K] [IsAlgClosed K] [CharZero K] {g : ℕ}
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g 1)
    (y : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of R))

private abbrev G := cartesianStableFamily F y
private abbrev X := F.prestable.curve
private abbrev C := (G F y).prestable.curve
private abbrev q := (G F y).prestable.projection
private abbrev p := pullback.fst F.prestable.projection y
private abbrev T := F.prestable.geometricFibres K y
private abbrev L := actualStableCanonicalModuleLine_arbitraryBase F

private def canonicalFrames (x : C F y) : ActualRelativeCanonicalModuleFrame (q F y) x := by
  let _ : IsProper (q F y) := (G F y).prestable.proper
  let _ : Flat (q F y) := (G F y).prestable.flat
  let _ : LocallyOfFinitePresentation (q F y) := (G F y).prestable.lfp
  exact actualRelativeCanonicalModuleFrameChoice_arbitraryBase (q F y)
    (fun E _ z => ((G F y).prestable.geometricFibres E z).nodal) x

variable {m : ℕ} (O : Fin m → (X F).Opens)
    (A : ∀ i, (L F).over (O i) ≅ SheafOfModules.unit ((X F).ringCatSheaf.over (O i)))
    {n : ℕ} (e : Fin (n + 1) ≃ IrreducibleComponent (C F y))

private abbrev U (i : Fin m) := p F y ⁻¹ᵁ O i
private abbrev u (i k : Fin m) : Γ(X F, O i ⊓ O k) := actualOpenFrameTransition O A i k
private abbrev w := actualZariskiGluedLine_restrictTransition O (u F O A) (p F y)
private abbrev N (i : Fin (n + 1)) :=
  actualIntegralSchemeNormalization (actualReducedCurveComponent (e i))
private abbrev ν (i : Fin (n + 1)) :=
  actualIntegralSchemeNormalizationMap (actualReducedCurveComponent (e i)) ≫
    actualReducedCurveComponentι (e i)
private abbrev s₀ : Fin 0 → (Spec (CommRingCat.of K) ⟶ C F y) := Fin.elim0

private abbrev degreePositive
    [IsReduced (C F y)] [IsNoetherian (C F y)] [IsProper (q F y)] (k : Fin (n + 1)) :=
  2 < 2 * Module.finrank K (nativeStructureCohomology (ν F y e k ≫ q F y) 1) +
    Nat.card (originalNormalizedSpecialPoints (q F y) e (s₀ F y) k)

set_option maxRecDepth 5100 in
set_option maxHeartbeats 8900000 in
-- The original normalized conductor zeros control all sufficiently high powers.
/-- Positive canonical degree on each original component gives eventual
Čech exactness in the actual inherited frames. -/
theorem actualForgetOnlyMarkFibre_eventualCech_of_positiveDegree
    (hO : iSup O = ⊤) (hAff : ∀ i, IsAffineOpen (O i))
    (hDegree :
      letI : IsReduced (C F y) := actualPointedPrestableGeometricFibre_isReduced F.prestable y
      letI : IsNoetherian (C F y) := actualPointedPrestableGeometricFibre_isNoetherian F.prestable y
      letI : IsProper (q F y) := (T F y).proper
      ∀ k, degreePositive F y e k) :
    ∃ a : ℕ, ∀ d : ℕ, a ≤ d → actualOrderedCechPositiveExact
      (actualFiniteOrderedCechComplex ((affineGroundModuleSheafFunctor (q F y)).obj
        (actualZariskiGluedLine (U F y O) (fun i k => w F y O A i k ^ d))) (U F y O)) := by
  let _ : IsReduced (C F y) := actualPointedPrestableGeometricFibre_isReduced F.prestable y
  let _ : IsNoetherian (C F y) := actualPointedPrestableGeometricFibre_isNoetherian F.prestable y
  let _ : IsProper (q F y) := (T F y).proper
  let _ : (C F y).IsSeparated := ⟨by rw [← terminal.comp_from (q F y)]; infer_instance⟩
  let _ : IsAffineHom (p F y) := MorphismProperty.pullback_fst _ _ (inferInstance : IsAffineHom y)
  let L₁ := (Scheme.Modules.pullback (p F y)).obj (L F)
  let V : Fin m → (C F y).Opens := U F y O
  let A₁ := actualRankOneFrame_pullback O A (p F y) (Iso.refl L₁) hO
  let B := canonicalFrames F y
  let M := actualCanonicalModuleAtlasLine B
  let a : L₁ ≅ M := actualStableCanonicalModuleLine_baseChangeIso_arbitraryBase F y
  have hV : iSup V = ⊤ := (p F y).iSup_preimage_eq_top hO
  have hAffV (i : Fin m) : IsAffineOpen (V i) := (hAff i).preimage (p F y)
  let b (k : Fin (n + 1)) := actualNormalizationComponentι (q F y) e k ≫
    (actualGenericStalkCoproductMap (C F y)).fromNormalization
  have hν (k : Fin (n + 1)) : b k = ν F y e k :=
    actualNormalizationComponentι_comp_normalization (q F y) e k
  have hZero : ActualNormalizedFramedModuleHasZeroSections (q F y) e L₁ := by
    intro k
    have hPos := hDegree k
    unfold degreePositive ν at hPos
    rw [Category.assoc] at hPos
    let _ := actualNormalizedComponent_isSeparated (q F y) e k (T F y).nodal
    obtain ⟨t⟩ := exists_actualNormalizedPositiveCanonicalConductor_rationalZero (q F y) e k
      (T F y).nodal (T F y).dimension.le hPos
    obtain ⟨c⟩ := actualStableNormalizedCanonicalConductorComparison (G F y) e k
    let D := (Scheme.Modules.pullback (b k)).mapIso a ≪≫ c
    obtain ⟨v, hv, hvt⟩ := exists_actualUnitSection_rationalZero_of_moduleIso D t.point t.value
      t.value_ne_zero t.value_pullback_zero
    exact ⟨t.point, v, hv, hvt⟩
  have hw := actualRankOneFrame_pullback_transition O A (p F y) (Iso.refl L₁) hO
  change (fun i k => (actualOpenFrameTransition V A₁ i k).val) =
    w F y O A at hw
  have hFin (k : Fin (n + 1)) : Module.Finite K
      (((affineGroundModuleSheafFunctor (b k ≫ q F y)).obj
        ((Scheme.Modules.pullback (b k)).obj M)).obj.obj (op ⊤)) := by
    rw [hν]
    exact actualForgetOnlyMarkFibre_normalizedCanonical_globalSections_finite F y e k
  obtain ⟨a, ha⟩ := exists_actualNodalFramedLinePower_orderedCech_positiveExact
    (q F y) (T F y) e B L₁ V A₁ hV hAffV hZero hFin
  refine ⟨a, fun d hd => ?_⟩
  let H (r : ∀ i k : Fin m, Γ(C F y, V i ⊓ V k)) : Prop :=
    actualOrderedCechPositiveExact (actualFiniteOrderedCechComplex
      ((affineGroundModuleSheafFunctor (q F y)).obj
        (actualZariskiGluedLine V (fun i k => r i k ^ d))) V)
  have hc : H (fun i k => (actualOpenFrameTransition V A₁ i k).val) := ha d hd V hV hAffV
  change H (w F y O A)
  exact Eq.mp (congrArg H hw) hc

end WP.AlgebraicGeometry.MarkedCurves
