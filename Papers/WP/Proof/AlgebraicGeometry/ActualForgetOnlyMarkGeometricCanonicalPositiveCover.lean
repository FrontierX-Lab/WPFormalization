import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkGeometricCanonicalGeneration
import Papers.WP.Proof.AlgebraicGeometry.ActualNodalFramedLinePositiveCoverFromZeroSections
import Papers.WP.Proof.AlgebraicGeometry.ActualNormalizedPositiveCanonicalConductorZero
import Papers.WP.Proof.AlgebraicGeometry.ActualOneMarkNormalizedCanonicalDegreeDichotomy

/-! The actual original canonical powers generate on each original
geometric fibre of genus at least two. -/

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

variable {m : ℕ} (O : Fin m → (X F).Opens)
    (A : ∀ i, (L F).over (O i) ≅ SheafOfModules.unit ((X F).ringCatSheaf.over (O i)))
    {n : ℕ} (e : Fin (n + 1) ≃ IrreducibleComponent (C F y))

private abbrev U (i : Fin m) := p F y ⁻¹ᵁ O i
private abbrev u (i k : Fin m) : Γ(X F, O i ⊓ O k) := actualOpenFrameTransition O A i k
private abbrev w := actualZariskiGluedLine_restrictTransition O (u F O A) (p F y)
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
-- Use actual conductor zeros to build original nonvanishing opens.
/-- If the original unmarked canonical degree is positive on every normalized
component, affine positive nonvanishing opens cover the original fibre. -/
theorem actualForgetOnlyMarkFibre_hasAffinePositiveCover_of_positiveDegree
    (hO : iSup O = ⊤) (hAff : ∀ i, IsAffineOpen (O i))
    (hDegree :
      letI : IsReduced (C F y) := actualPointedPrestableGeometricFibre_isReduced F.prestable y
      letI : IsNoetherian (C F y) := actualPointedPrestableGeometricFibre_isNoetherian F.prestable y
      letI : IsProper (q F y) := (T F y).proper
      ∀ k, 2 < 2 * Module.finrank K (nativeStructureCohomology (ν F y e k ≫ q F y) 1) +
        Nat.card (originalNormalizedSpecialPoints (q F y) e (s₀ F y) k)) :
    ∀ x : C F y, ∃ (d : ℕ) (_ : 0 < d)
      (s : actualZariskiLinePowerSections (U F y O) (w F y O A) d),
      x ∈ actualZariskiLinePowerSections_nonvanishing (U F y O) (w F y O A) s ∧
        IsAffineOpen (actualZariskiLinePowerSections_nonvanishing (U F y O) (w F y O A) s) := by
  let _ : IsReduced (C F y) := actualPointedPrestableGeometricFibre_isReduced F.prestable y
  let _ : IsNoetherian (C F y) := actualPointedPrestableGeometricFibre_isNoetherian F.prestable y
  let _ : IsProper (q F y) := (T F y).proper
  let _ : (C F y).IsSeparated := ⟨by rw [← terminal.comp_from (q F y)]; infer_instance⟩
  let _ : IsAffineHom (p F y) := MorphismProperty.pullback_fst _ _ (inferInstance : IsAffineHom y)
  let L₁ := (Scheme.Modules.pullback (p F y)).obj (L F)
  let V : Fin m → (C F y).Opens := U F y O
  let A₁ := actualRankOneFrame_pullback O A (p F y) (Iso.refl L₁) hO
  let a := actualStableCanonicalModuleLine_baseChangeIso_arbitraryBase F y
  have hV : iSup V = ⊤ := (p F y).iSup_preimage_eq_top hO
  have hAffV (i : Fin m) : IsAffineOpen (V i) := (hAff i).preimage (p F y)
  let b (k : Fin (n + 1)) := actualNormalizationComponentι (q F y) e k ≫
    (actualGenericStalkCoproductMap (C F y)).fromNormalization
  have hZero : ActualNormalizedFramedModuleHasZeroSections (q F y) e L₁ := by
    intro k
    have hPos := hDegree k
    unfold ν at hPos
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
  change (fun i k => (actualOpenFrameTransition V A₁ i k).val) = w F y O A at hw
  have hWin (i : Fin m) : IsAffineOpen ((⊤ : (C F y).Opens) ⊓ V i) := by
    simpa only [top_inf_eq] using hAffV i
  have hOverlap (i k : Fin m) : IsAffineOpen ((⊤ : (C F y).Opens) ⊓ (V i ⊓ V k)) := by
    let _ : IsSeparated (terminal.from (C F y)) := by
      rw [← terminal.comp_from (q F y)]
      infer_instance
    let _ : IsClosedImmersion (pullback.diagonal (terminal.from (C F y))) := inferInstance
    let hDiagonal : IsAffineHom (pullback.diagonal (terminal.from (C F y))) := inferInstance
    simpa only [top_inf_eq] using @IsAffineOpen.inf (C F y) hDiagonal _ _ (hAffV i) (hAffV k)
  let H (r : ∀ i k : Fin m, Γ(C F y, V i ⊓ V k)) : Prop :=
    ∀ x : C F y, ∃ (d : ℕ) (_ : 0 < d) (s : actualZariskiLinePowerSections V r d),
      x ∈ actualZariskiLinePowerSections_nonvanishing V r s ∧
        IsAffineOpen (actualZariskiLinePowerSections_nonvanishing V r s)
  have hFrame : H (fun i k => (actualOpenFrameTransition V A₁ i k).val) :=
    actualNodalFramedLine_affinePositiveCover_of_normalizedZeroSections (q F y)
      (T F y).nodal (T F y).dimension.le e L₁ V A₁ hV hWin hOverlap hZero
  change H (w F y O A)
  exact Eq.mp (congrArg H hw) hFrame

set_option maxRecDepth 5100 in
set_option maxHeartbeats 6800000 in
-- The actual degree dichotomy covers the positive and exceptional normalized components.
/-- The original canonical powers generate at all points of each original
geometric fibre of genus at least two. -/
theorem actualForgetOnlyMarkFibre_hasPositiveCover
    (hO : iSup O = ⊤) (hAff : ∀ i, IsAffineOpen (O i)) (hRange : 2 < 2 * g) :
    actualZariskiLineSectionProj_hasPositiveCover (U F y O) (w F y O A) := by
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
  · intro x
    obtain ⟨d, hd, s, hx, _⟩ :=
      actualForgetOnlyMarkFibre_hasAffinePositiveCover_of_positiveDegree F y O A e hO hAff hPos x
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx
    exact ⟨d, hd, s, i, hi⟩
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
  exact actualForgetOnlyMarkGeometricCanonical_hasPositiveCover_of_badComponent_genusAtLeastTwo
    F y O A e k hO hAff hRange hg hn hs

end WP.AlgebraicGeometry.MarkedCurves
