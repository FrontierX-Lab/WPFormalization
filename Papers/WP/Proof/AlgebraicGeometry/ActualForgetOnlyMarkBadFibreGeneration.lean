import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkBadCanonicalFibre
import Papers.WP.Proof.AlgebraicGeometry.ActualPointedPrestableGeometricFibreStructure
import Papers.WP.Proof.AlgebraicGeometry.ActualTrivialLinePowerNonvanishing
import Papers.WP.Proof.AlgebraicGeometry.ActualZariskiLineSectionProjGeneratedOpen

/-! On a destabilizing normalized component, the original canonical
section-generated open either contains the whole component or misses it. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.AlgebraicGeometry WP.AlgebraicGeometry.CurveGenus WP.Geometry.Prestable
open WP.Geometry.SectionConormal WP.Geometry.GroundSections WP.Geometry.ProjectiveLineSections
open WP.Geometry.ProjectiveNodeComponents WP.Geometry.NonzeroProjectiveLine

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R K : Type} [CommRing R] [Field K] [IsAlgClosed K] [CharZero K] {g : ℕ}
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g 1)
    (y : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of R))

private abbrev C := (cartesianStableFamily F y).prestable.curve
private abbrev q := (cartesianStableFamily F y).prestable.projection
private abbrev L := actualStableCanonicalModuleLine_arbitraryBase F

variable {n : ℕ} (e : Fin (n + 1) ≃ IrreducibleComponent (C F y)) (j : Fin (n + 1))

private abbrev N := actualIntegralSchemeNormalization (actualReducedCurveComponent (e j))
private abbrev ν := actualIntegralSchemeNormalizationMap (actualReducedCurveComponent (e j)) ≫
    actualReducedCurveComponentι (e j)
private abbrev r := ν F y e j ≫ q F y

variable {ι : Type} (O : ι → F.prestable.curve.Opens)
    (A : ∀ i, (L F).over (O i) ≅
      SheafOfModules.unit (F.prestable.curve.ringCatSheaf.over (O i)))

private abbrev u (i k : ι) : Γ(F.prestable.curve, O i ⊓ O k) :=
  ↑(actualOpenFrameTransition O A i k)
private abbrev f := ν F y e j ≫ pullback.fst F.prestable.projection y

set_option maxRecDepth 4200 in
set_option maxHeartbeats 3700000 in
-- Read global regular functions on the same original normalized projective line.
/-- Pull back the full original generated open to the normalized
destabilizing component. One original positive section nonzero at any point
then suffices to put the whole component in the domain of the canonical map. -/
theorem actualForgetOnlyMarkBadFibre_generatedOpen_top_or_bot
    (hO : iSup O = ⊤)
    (hGenus : Module.finrank K (nativeStructureCohomology (r F y e j) 1) = 0)
    (hBranches :
      letI : IsReduced (C F y) := actualPointedPrestableGeometricFibre_isReduced F.prestable y
      letI : IsNoetherian (C F y) := actualPointedPrestableGeometricFibre_isNoetherian F.prestable y
      letI : IsProper (q F y) := (F.prestable.geometricFibres K y).proper
      Nat.card (originalNormalizedSpecialPoints (q F y) e
        (Fin.elim0 : Fin 0 → (Spec (CommRingCat.of K) ⟶ C F y)) j) = 2) :
    f F y e j ⁻¹ᵁ actualZariskiLineSectionProj_generatedOpen O (u F O A) = ⊤ ∨
      f F y e j ⁻¹ᵁ actualZariskiLineSectionProj_generatedOpen O (u F O A) = ⊥ := by
  let _ : IsReduced (C F y) := actualPointedPrestableGeometricFibre_isReduced F.prestable y
  let _ : IsNoetherian (C F y) := actualPointedPrestableGeometricFibre_isNoetherian F.prestable y
  let T := F.prestable.geometricFibres K y
  let _ : IsProper (q F y) := T.proper
  obtain ⟨E, hE, _⟩ := exists_actualNormalizedTwoBranchProjectiveLine
    (q F y) e j T.nodal T.dimension.le hGenus hBranches
  have hC := constants_bijective_of_iso E (r F y e j) (lineStructureMorphism K) hE
    (constants_bijective K)
  have hConst : ∀ b : Γ(N F y e j, ⊤), b = 0 ∨ IsUnit b := by
    intro b
    obtain ⟨c, rfl⟩ := hC.surjective b
    by_cases h : c = 0
    · left
      rw [h, map_zero]
    · exact Or.inr ((isUnit_iff_ne_zero.mpr h).map (constants (r F y e j)).hom)
  let v := actualNormalizationComponentι (q F y) e j ≫
    (actualGenericStalkCoproductMap (C F y)).fromNormalization
  have hv : v = ν F y e j := actualNormalizationComponentι_comp_normalization (q F y) e j
  let hLine := actualForgetOnlyMarkBadCanonicalFibre_unitIso F y e j hGenus hBranches
  have hUnit : (Scheme.Modules.pullback (f F y e j)).obj (L F) ≅ unit (N F y e j) := by
    change (Scheme.Modules.pullback (ν F y e j ≫ pullback.fst F.prestable.projection y)).obj
      (L F) ≅ unit (N F y e j)
    rw [← hv]
    exact hLine
  let W {d : ℕ} (s : actualZariskiLinePowerSections O (u F O A) d) :=
    f F y e j ⁻¹ᵁ actualZariskiLinePowerSections_nonvanishing O (u F O A) s
  have hW {d : ℕ} (s : actualZariskiLinePowerSections O (u F O A) d) :
      W s = ⊤ ∨ W s = ⊥ :=
    actualTrivialPullbackLinePower_nonvanishing_top_or_bot O A (f F y e j) hO hUnit hConst s
  rw [actualZariskiLineSectionProj_preimage_generatedOpen]
  change (⨆ (d : ℕ) (_ : 0 < d) (s : actualZariskiLinePowerSections O (u F O A) d), W s) = ⊤ ∨
    (⨆ (d : ℕ) (_ : 0 < d) (s : actualZariskiLinePowerSections O (u F O A) d), W s) = ⊥
  by_cases h : ∃ (d : ℕ) (_ : 0 < d) (s : actualZariskiLinePowerSections O (u F O A) d), W s = ⊤
  · obtain ⟨d, hd, s, hs⟩ := h
    refine Or.inl (top_unique ?_)
    rw [← hs]
    exact le_iSup_of_le d (le_iSup_of_le hd (le_iSup _ s))
  · right
    apply iSup_eq_bot.mpr
    intro d
    apply iSup_eq_bot.mpr
    intro hd
    apply iSup_eq_bot.mpr
    intro s
    exact (hW s).resolve_left (fun hs => h ⟨d, hd, s, hs⟩)

end WP.AlgebraicGeometry.MarkedCurves
