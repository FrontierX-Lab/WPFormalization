import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkFibreNormalizedCanonicalSectionsFinite
import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkOriginalGoodFibreComponents
import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkBadCanonicalFibre
import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkBadFibreExternalAttachment
import Papers.WP.Proof.AlgebraicGeometry.ActualStableFieldMarkLiftOnComponent
import Papers.WP.Proof.AlgebraicGeometry.ActualNodalFramedLineEventualCechOneTrivial
import Papers.WP.Proof.AlgebraicGeometry.ActualTrivialPullbackLinePowerIso
import Papers.WP.Proof.AlgebraicGeometry.ActualProperConnectedGroundConstants
import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkFibrePositiveDegreeEventualCech
import Papers.WP.Proof.AlgebraicGeometry.ActualOneMarkNormalizedCanonicalDegreeDichotomy

/-! The actual canonical power on the original bad geometric fibre has
eventually exact positive Čech cochains on finite affine covers. -/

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
    {n : ℕ} (e : Fin (n + 1) ≃ IrreducibleComponent (C F y)) (j : Fin (n + 1))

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
set_option maxHeartbeats 7600000 in
-- Actual normalized conductor coefficients supply the finiteness used in duality.
/-- Sufficiently high powers in the original canonical frames have exact
positive ordered Čech complex on the original bad geometric fibre. -/
theorem actualForgetOnlyMarkBadFibre_exists_eventual_orderedCech_positiveExact
    (hO : iSup O = ⊤) (hAff : ∀ i, IsAffineOpen (O i)) (hRange : 2 < 2 * g)
    (hGenus : Module.finrank K (nativeStructureCohomology (ν F y e j ≫ q F y) 1) = 0)
    (hBranches :
      letI : IsReduced (C F y) := actualPointedPrestableGeometricFibre_isReduced F.prestable y
      letI : IsNoetherian (C F y) := actualPointedPrestableGeometricFibre_isNoetherian F.prestable y
      letI : IsProper (q F y) := (T F y).proper
      Nat.card (originalNormalizedSpecialPoints (q F y) e
        (Fin.elim0 : Fin 0 → (Spec (CommRingCat.of K) ⟶ C F y)) j) = 2)
    (hMark : (G F y).prestable.marks 0 (IsLocalRing.closedPoint K) ∈ (e j).val) :
    ∃ a : ℕ, ∀ d : ℕ, a ≤ d → actualOrderedCechPositiveExact
      (actualFiniteOrderedCechComplex ((affineGroundModuleSheafFunctor (q F y)).obj
        (actualZariskiGluedLine (U F y O) (fun i k => w F y O A i k ^ d))) (U F y O)) := by
  let _ : IsReduced (C F y) := actualPointedPrestableGeometricFibre_isReduced F.prestable y
  let _ : IsNoetherian (C F y) := actualPointedPrestableGeometricFibre_isNoetherian F.prestable y
  let _ : IsProper (q F y) := (T F y).proper
  let _ : (C F y).IsSeparated := ⟨by rw [← terminal.comp_from (q F y)]; infer_instance⟩
  let _ : IsAffineHom (p F y) := MorphismProperty.pullback_fst _ _ (inferInstance : IsAffineHom y)
  let L₁ := (Scheme.Modules.pullback (p F y)).obj (L F)
  let A₁ := actualRankOneFrame_pullback O A (p F y) (Iso.refl L₁) hO
  let B := canonicalFrames F y
  let M := actualCanonicalModuleAtlasLine B
  let V : Fin m → (C F y).Opens := U F y O
  have hV : iSup V = ⊤ := (p F y).iSup_preimage_eq_top hO
  have hAffV (i : Fin m) : IsAffineOpen (V i) := (hAff i).preimage (p F y)
  obtain ⟨hLift, hSmooth⟩ :=
    actualStableFieldMark_lift_on_normalizedComponent (G F y) 0 (e j) hMark
  let b (k : Fin (n + 1)) := actualNormalizationComponentι (q F y) e k ≫
    (actualGenericStalkCoproductMap (C F y)).fromNormalization
  have hν (k : Fin (n + 1)) : b k = ν F y e k :=
    actualNormalizationComponentι_comp_normalization (q F y) e k
  let a₀ : (Scheme.Modules.pullback (b j)).obj L₁ ≅ unit (N F y e j) :=
    (Scheme.Modules.pullbackComp (b j) (p F y)).app (L F) ≪≫
      actualForgetOnlyMarkBadCanonicalFibre_unitIso F y e j hGenus hBranches
  let a₁ := ((Scheme.Modules.pullbackCongr (hν j)).app L₁).symm ≪≫ a₀
  let a : L₁ ≅ M := actualStableCanonicalModuleLine_baseChangeIso_arbitraryBase F y
  let hCanonical := (Scheme.Modules.pullback (ν F y e j)).mapIso a.symm ≪≫ a₁
  have hConst : Function.Surjective (constants (ν F y e j ≫ q F y)) := by
    let i := actualReducedCurveComponentι (e j)
    let v := actualIntegralSchemeNormalizationMap (actualReducedCurveComponent (e j))
    let _ : IsFinite v := actualIntegralSchemeNormalizationMap_finite (i ≫ q F y)
    let _ : IsProper (ν F y e j ≫ q F y) := inferInstanceAs (IsProper ((v ≫ i) ≫ q F y))
    exact (actualProperConnectedReduced_groundConstants_bijective (ν F y e j ≫ q F y)).2
  have hAttach := actualForgetOnlyMarkBadFibre_exists_rationalAttachment F y e j hRange
    hGenus hBranches
  let Power (d : ℕ) := actualZariskiGluedLine V
    (fun i k => (actualOpenFrameTransition V A₁ i k).val ^ d)
  have hPower (d : ℕ) : Nonempty ((Scheme.Modules.pullback (ν F y e j)).obj (Power d) ≅
      unit (N F y e j)) :=
    ⟨actualTrivialPullbackFramedLinePower_unitIso V A₁ (ν F y e j) hV a₁ d⟩
  have hLocal (k : {k : Fin (n + 1) // k ≠ j}) : ∃ m : ℕ, ∀ d : ℕ, m ≤ d →
      Subsingleton ((Scheme.Modules.pullback (ν F y e k.val)).obj (Power d) ⟶
        (Scheme.Modules.pullback (ν F y e k.val)).obj M) := by
    have hZero := actualForgetOnlyMarkGeometricCanonical_goodComponent_hasRationalZero F y e j
      (by omega) hLift hSmooth k.val k.property
    change ∃ (x : Spec (CommRingCat.of K) ⟶ N F y e k.val)
      (t : unit (N F y e k.val) ⟶ (Scheme.Modules.pullback (b k.val)).obj L₁),
      t ≠ 0 ∧ (Scheme.Modules.pullback x).map t = 0 at hZero
    rw [hν] at hZero
    exact exists_actualNodalFramedLinePower_componentHom_subsingleton
      (q F y) e B L₁ V A₁ hV hAffV k.val hZero
      (actualForgetOnlyMarkFibre_normalizedCanonical_globalSections_finite F y e k.val)
  obtain ⟨cutoff, hCutoff⟩ :=
    exists_actualNodalFramedLinePower_orderedCech_positiveExact_of_oneTrivialComponent
    (q F y) (T F y) e j B L₁ V A₁ hV hLocal hPower hCanonical hConst hAttach
  refine ⟨cutoff, fun d hd => ?_⟩
  have hw := actualRankOneFrame_pullback_transition O A (p F y) (Iso.refl L₁) hO
  change (fun i k => (actualOpenFrameTransition V A₁ i k).val) =
    w F y O A at hw
  let H (r : ∀ i k : Fin m, Γ(C F y, V i ⊓ V k)) : Prop :=
    actualOrderedCechPositiveExact (actualFiniteOrderedCechComplex
      ((affineGroundModuleSheafFunctor (q F y)).obj
        (actualZariskiGluedLine V (fun i k => r i k ^ d))) V)
  have h : H (fun i k => (actualOpenFrameTransition V A₁ i k).val) :=
    hCutoff d hd V hV hAffV
  change H (w F y O A)
  exact Eq.mp (congrArg H hw) h

set_option maxRecDepth 5100 in
set_option maxHeartbeats 6800000 in
-- Use the original component degree dichotomy and the actual marked point.
/-- On each original geometric fibre of genus at least two, the ordered
Čech cohomology of the actual canonical powers eventually vanishes. -/
theorem actualForgetOnlyMarkFibre_eventualCech
    (hO : iSup O = ⊤) (hAff : ∀ i, IsAffineOpen (O i)) (hRange : 2 < 2 * g) :
    ∃ a : ℕ, ∀ d : ℕ, a ≤ d → actualOrderedCechPositiveExact
      (actualFiniteOrderedCechComplex ((affineGroundModuleSheafFunctor (q F y)).obj
        (actualZariskiGluedLine (U F y O) (fun i k => w F y O A i k ^ d))) (U F y O)) := by
  classical
  let _ : IsReduced (C F y) := actualPointedPrestableGeometricFibre_isReduced F.prestable y
  let _ : IsNoetherian (C F y) := actualPointedPrestableGeometricFibre_isNoetherian F.prestable y
  let _ : IsProper (q F y) := (T F y).proper
  let _ : ConnectedSpace (C F y) := actualPointedPrestableGeometricFibre_connectedSpace
    F.prestable y
  let s := (G F y).prestable.marks
  let _ : Finite (MarkedFamilyIso (q F y) (q F y) s s) := F.stable K y
  obtain ⟨_, ⟨e⟩⟩ :=
    exists_actualPointedPrestableGeometricFibre_componentEnumeration F.prestable y
  by_cases hPos : ∀ k, degreePositive F y e k
  · exact actualForgetOnlyMarkFibre_eventualCech_of_positiveDegree F y O A e
      hO hAff hPos
  rw [not_forall] at hPos
  obtain ⟨k, hk⟩ := hPos
  let z := s 0 (IsLocalRing.closedPoint K)
  let D : IrreducibleComponent (C F y) :=
    ⟨irreducibleComponent z, irreducibleComponent_mem_irreducibleComponents z⟩
  have hz : z ∈ D.val := mem_irreducibleComponent
  have hSmooth := (actualStableFieldMark_lift_on_normalizedComponent (G F y) 0 D hz).2
  have h := actualOneMark_normalizedCanonicalDegree_or_twoBranchesWithMark (q F y) e k s
    (G F y).prestable.section_eq (T F y).nodal (T F y).dimension.le hSmooth hRange (T F y).genus
  have hAlt : degreePositive F y e k ∨
      (Module.finrank K (nativeStructureCohomology (ν F y e k ≫ q F y) 1) = 0 ∧
        Nat.card (originalNormalizedSpecialPoints (q F y) e (s₀ F y) k) = 2 ∧
        s 0 (IsLocalRing.closedPoint K) ∈ (e k).val) := by
    let r := actualIntegralSchemeNormalizationMap (actualReducedCurveComponent (e k)) ≫
      actualReducedCurveComponentι (e k) ≫ q F y
    have hr : ν F y e k ≫ q F y = r := Category.assoc _ _ _
    change 2 < 2 * Module.finrank K (nativeStructureCohomology r 1) +
        Nat.card (originalNormalizedSpecialPoints (q F y) e (s₀ F y) k) ∨
      (Module.finrank K (nativeStructureCohomology r 1) = 0 ∧
        Nat.card (originalNormalizedSpecialPoints (q F y) e (s₀ F y) k) = 2 ∧
        s 0 (IsLocalRing.closedPoint K) ∈ (e k).val) at h
    unfold degreePositive
    rw [hr]
    exact h
  obtain ⟨hg, hn, hs⟩ := hAlt.resolve_left hk
  exact actualForgetOnlyMarkBadFibre_exists_eventual_orderedCech_positiveExact
    F y O A e k hO hAff hRange hg hn hs

end WP.AlgebraicGeometry.MarkedCurves
