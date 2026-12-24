import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkBadCanonicalFibre
import Papers.WP.Proof.AlgebraicGeometry.ActualPointedPrestableGeometricFibreStructure
import Papers.WP.Proof.AlgebraicGeometry.ActualTrivialLinePowerNonvanishing

/-! A trivial normalized canonical line has a nowhere-vanishing section
of every original pulled power in its exact inherited frames. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.AlgebraicGeometry WP.AlgebraicGeometry.CurveGenus WP.Geometry.Prestable
open WP.Geometry.SectionConormal WP.Geometry.ProjectiveNodeComponents

namespace WP.AlgebraicGeometry.MarkedCurves

section Trivial

variable {X Y : Scheme.{0}} {M : X.Modules} {ι : Type} (O : ι → X.Opens)
    (A : ∀ i, M.over (O i) ≅ SheafOfModules.unit (X.ringCatSheaf.over (O i))) (f : Y ⟶ X)

private abbrev unitOpen (_ : Unit) : Y.Opens := ⊤
private abbrev unitFrame (i : Unit) : (SheafOfModules.unit Y.ringCatSheaf).over (unitOpen i) ≅
    SheafOfModules.unit (Y.ringCatSheaf.over (unitOpen i)) := Iso.refl _
private abbrev unitTransition (i j : Unit) : Γ(Y, unitOpen i ⊓ unitOpen j) :=
  ↑(actualOpenFrameTransition (unitOpen (Y := Y)) (unitFrame (Y := Y)) i j)
private abbrev u (i j : ι) : Γ(X, O i ⊓ O j) := ↑(actualOpenFrameTransition O A i j)

set_option maxRecDepth 3000 in
set_option maxHeartbeats 3400000 in
-- Transfer the unit section through the isomorphism to the original pulled frame.
/-- Every literal power of a trivialized pulled line has a section whose
nonvanishing open is the whole pullback scheme. -/
theorem actualTrivialPullbackLinePower_exists_nonvanishing_top
    (hO : iSup O = ⊤)
    (E : (Scheme.Modules.pullback f).obj M ≅ SheafOfModules.unit Y.ringCatSheaf)
    (d : ℕ) :
    ∃ t : actualZariskiLinePowerSections (fun i => f ⁻¹ᵁ O i)
        (actualZariskiGluedLine_restrictTransition O (u O A) f) d,
      actualZariskiLinePowerSections_nonvanishing (fun i => f ⁻¹ᵁ O i)
        (actualZariskiGluedLine_restrictTransition O (u O A) f) t = ⊤ := by
  let s : actualZariskiLinePowerSections (unitOpen (Y := Y)) unitTransition d :=
    ⟨fun _ => 1, by
      intro i j
      have h : j = i := Subsingleton.elim _ _
      subst j
      let U : Y.Opens := unitOpen i
      let V := (⊤ : Y.Opens) ⊓ (U ⊓ U)
      let hV : V ≤ U := inf_le_right.trans inf_le_left
      let hD : U ≤ U ⊓ U := le_inf le_rfl le_rfl
      let hR : V ≤ (⊤ : Y.Opens) ⊓ U := inf_le_inf_left _ inf_le_left
      have hDiag : openCoefficientRestriction hD (unitTransition (Y := Y) i i) = 1 :=
        actualOpenFrameTransition_diagonal (unitOpen (Y := Y)) (unitFrame (Y := Y)) i
      have hUnit : openCoefficientRestriction (hV.trans hD) (unitTransition i i) = 1 := by
        rw [openCoefficientRestriction_trans hD hV, RingHom.comp_apply, hDiag, map_one]
      change openCoefficientRestriction hR 1 =
        openCoefficientRestriction (hV.trans hD) (unitTransition i i ^ d) *
          openCoefficientRestriction hR 1
      rw [map_pow, hUnit, one_pow]
      simp only [map_one, mul_one]⟩
  have hs : actualZariskiLinePowerSections_nonvanishing
      (unitOpen (Y := Y)) unitTransition s = ⊤ := by
    simp only [actualZariskiLinePowerSections_nonvanishing, iSup_unique]
    change Y.basicOpen (1 : Γ(Y, (⊤ : Y.Opens) ⊓ ⊤)) = ⊤
    rw [Y.basicOpen_one, inf_top_eq]
  let V : ι → Y.Opens := fun i => f ⁻¹ᵁ O i
  let I := (Scheme.Modules.pullback f).obj M
  let B := actualRankOneFrame_pullback O A f (Iso.refl I) hO
  have hV : iSup V = ⊤ := f.iSup_preimage_eq_top hO
  have hUnit : iSup (unitOpen (Y := Y)) = ⊤ := iSup_const
  let t := actualRankOnePowerSections_isoOfSheafIso unitOpen unitFrame V B E.symm hUnit hV d s
  have ht := actualRankOnePowerSections_isoOfSheafIso_nonvanishing unitOpen unitFrame V B
    E.symm hUnit hV s
  have hu := actualRankOneFrame_pullback_transition O A f (Iso.refl I) hO
  obtain ⟨z, hz⟩ := actualZariskiLinePowerSections_nonvanishing_of_coefficients_eq V hu t
  exact ⟨z, hz.trans (ht.trans hs)⟩

end Trivial

variable {R K : Type} [CommRing R] [Field K] [IsAlgClosed K] [CharZero K] {g : ℕ}
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g 1)
    (y : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of R))

private abbrev C := (cartesianStableFamily F y).prestable.curve
private abbrev q := (cartesianStableFamily F y).prestable.projection
private abbrev L := actualStableCanonicalModuleLine_arbitraryBase F

variable {n : ℕ} (e : Fin (n + 1) ≃ IrreducibleComponent (C F y)) (j : Fin (n + 1))

private abbrev ν := actualIntegralSchemeNormalizationMap (actualReducedCurveComponent (e j)) ≫
    actualReducedCurveComponentι (e j)
private abbrev r := ν F y e j ≫ q F y
private abbrev f := ν F y e j ≫ pullback.fst F.prestable.projection y

variable {ι : Type} (O : ι → F.prestable.curve.Opens)
    (A : ∀ i, (L F).over (O i) ≅
      SheafOfModules.unit (F.prestable.curve.ringCatSheaf.over (O i)))

set_option maxRecDepth 3900 in
set_option maxHeartbeats 4000000 in
-- The normalized line is the original canonical pullback, with the same degree on every frame.
/-- On the original destabilizing normalized component, every degree has
an inherited canonical power section nonvanishing at both conductor branches. -/
theorem actualForgetOnlyMarkBadFibreNormalized_exists_nonvanishing_top
    (hO : iSup O = ⊤)
    (hGenus : Module.finrank K (nativeStructureCohomology (r F y e j) 1) = 0)
    (hBranches :
      letI : IsReduced (C F y) := actualPointedPrestableGeometricFibre_isReduced F.prestable y
      letI : IsNoetherian (C F y) := actualPointedPrestableGeometricFibre_isNoetherian F.prestable y
      letI : IsProper (q F y) := (F.prestable.geometricFibres K y).proper
      Nat.card (originalNormalizedSpecialPoints (q F y) e
        (Fin.elim0 : Fin 0 → (Spec (CommRingCat.of K) ⟶ C F y)) j) = 2) (d : ℕ) :
    ∃ t : actualZariskiLinePowerSections (fun i => f F y e j ⁻¹ᵁ O i)
        (actualZariskiGluedLine_restrictTransition O (u O A) (f F y e j)) d,
      actualZariskiLinePowerSections_nonvanishing (fun i => f F y e j ⁻¹ᵁ O i)
        (actualZariskiGluedLine_restrictTransition O (u O A) (f F y e j)) t = ⊤ := by
  let _ : IsReduced (C F y) := actualPointedPrestableGeometricFibre_isReduced F.prestable y
  let _ : IsNoetherian (C F y) := actualPointedPrestableGeometricFibre_isNoetherian F.prestable y
  let _ : IsProper (q F y) := (F.prestable.geometricFibres K y).proper
  let v := actualNormalizationComponentι (q F y) e j ≫
    (actualGenericStalkCoproductMap (C F y)).fromNormalization
  have hv : v = ν F y e j := actualNormalizationComponentι_comp_normalization (q F y) e j
  have hUnit : (Scheme.Modules.pullback (f F y e j)).obj (L F) ≅ unit _ := by
    change (Scheme.Modules.pullback (ν F y e j ≫ pullback.fst F.prestable.projection y)).obj
      (L F) ≅ unit _
    rw [← hv]
    exact actualForgetOnlyMarkBadCanonicalFibre_unitIso F y e j hGenus hBranches
  exact actualTrivialPullbackLinePower_exists_nonvanishing_top O A (f F y e j) hO hUnit d

end WP.AlgebraicGeometry.MarkedCurves
