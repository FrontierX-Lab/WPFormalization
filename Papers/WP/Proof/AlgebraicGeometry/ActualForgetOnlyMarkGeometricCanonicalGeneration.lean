import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkBadFibreNormalizedFullSection
import Papers.WP.Proof.AlgebraicGeometry.ActualNodalLinePowerGenerationWithOneTrivialComponent
import Papers.WP.Proof.AlgebraicGeometry.ActualNodalNormalizedConductorComponentCount
import Papers.WP.Proof.AlgebraicGeometry.ActualNodalNormalizedConductorPointFibreCount
import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkOriginalGoodFibreComponentCover
import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkBadFibreExternalAttachment
import Papers.WP.Proof.AlgebraicGeometry.ActualStableFieldMarkLiftOnComponent

/-! Positive generation on an actual geometric fibre of the original
one-marked family, using the literal restriction of its canonical frames. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.AlgebraicGeometry WP.AlgebraicGeometry.CurveGenus WP.Geometry.Prestable
open WP.Geometry.SectionConormal

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R K : Type} [CommRing R] [Field K] [IsAlgClosed K] [CharZero K] {g : ℕ}
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g 1)
    (y : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of R))

private abbrev X := F.prestable.curve
private abbrev C := (cartesianStableFamily F y).prestable.curve
private abbrev q := (cartesianStableFamily F y).prestable.projection
private abbrev L := actualStableCanonicalModuleLine_arbitraryBase F
private abbrev f := pullback.fst F.prestable.projection y
private abbrev T := F.prestable.geometricFibres K y

variable {m : ℕ} (O : Fin m → (X F).Opens)
    (A : ∀ i, (L F).over (O i) ≅ SheafOfModules.unit ((X F).ringCatSheaf.over (O i)))

private abbrev u (i j : Fin m) : Γ(X F, O i ⊓ O j) := actualOpenFrameTransition O A i j
private abbrev V (i : Fin m) := f F y ⁻¹ᵁ O i
private abbrev v := actualZariskiGluedLine_restrictTransition O (u F O A) (f F y)

variable {n : ℕ} (e : Fin (n + 1) ≃ IrreducibleComponent (C F y)) (j : Fin (n + 1))

private abbrev N (k : Fin (n + 1)) :=
  actualIntegralSchemeNormalization (actualReducedCurveComponent (e k))
private abbrev ν (k : Fin (n + 1)) :=
  actualIntegralSchemeNormalizationMap (actualReducedCurveComponent (e k)) ≫
    actualReducedCurveComponentι (e k)

set_option maxRecDepth 4800 in
set_option maxHeartbeats 7000000 in
-- Use the same actual normalization, conductor points, and affine frames as on the original fibre.
/-- In the original unstable-after-forgetting fibre, the two-branch
rational component and the positive covers on the other normalized
components give a positive cover of the canonical line on the whole fibre. -/
theorem actualForgetOnlyMarkGeometricCanonical_hasPositiveCover_of_badComponent
    (hO : iSup O = ⊤) (hAff : ∀ i, IsAffineOpen (O i))
    (hGenus : Module.finrank K (nativeStructureCohomology (ν F y e j ≫ q F y) 1) = 0)
    (hBranches :
      letI : IsReduced (C F y) := actualPointedPrestableGeometricFibre_isReduced F.prestable y
      letI : IsNoetherian (C F y) := actualPointedPrestableGeometricFibre_isNoetherian F.prestable y
      letI : IsProper (q F y) := (T F y).proper
      Nat.card (originalNormalizedSpecialPoints (q F y) e
        (Fin.elim0 : Fin 0 → (Spec (CommRingCat.of K) ⟶ C F y)) j) = 2)
    (hExternal : ∃ (k : Fin (n + 1)) (_ : j ≠ k) (x : C F y),
      x ∈ (e j).val ∧ x ∈ (e k).val ∧ x ∈ Set.range (actualNodalSingularι (q F y)))
    (hGood :
      letI : IsReduced (C F y) := actualPointedPrestableGeometricFibre_isReduced F.prestable y
      letI : IsNoetherian (C F y) := actualPointedPrestableGeometricFibre_isNoetherian F.prestable y
      letI : IsProper (q F y) := (T F y).proper
      let W (k : Fin (n + 1)) (i : Fin m) :=
        actualNormalizationComponentι (q F y) e k ⁻¹ᵁ
          (actualGenericStalkCoproductMap (C F y)).fromNormalization ⁻¹ᵁ V F y O i
      let w (k : Fin (n + 1)) := actualZariskiGluedLine_restrictTransition
        (fun i => (actualGenericStalkCoproductMap (C F y)).fromNormalization ⁻¹ᵁ V F y O i)
        (actualZariskiGluedLine_restrictTransition (V F y O) (v F y O A)
          (actualGenericStalkCoproductMap (C F y)).fromNormalization)
        (actualNormalizationComponentι (q F y) e k)
      ∀ (k) (_ : k ≠ j) (x : N F y e k),
        ∃ (d : ℕ) (_ : 0 < d) (s : actualZariskiLinePowerSections (W k) (w k) d),
          x ∈ actualZariskiLinePowerSections_nonvanishing (W k) (w k) s ∧
            IsAffineOpen (actualZariskiLinePowerSections_nonvanishing (W k) (w k) s)) :
    actualZariskiLineSectionProj_hasPositiveCover (V F y O) (v F y O A) := by
  let _ : IsReduced (C F y) := actualPointedPrestableGeometricFibre_isReduced F.prestable y
  let _ : IsNoetherian (C F y) := actualPointedPrestableGeometricFibre_isNoetherian F.prestable y
  let _ : IsProper (q F y) := (T F y).proper
  let _ : (C F y).IsSeparated := ⟨by rw [← terminal.comp_from (q F y)]; infer_instance⟩
  let _ : IsAffineHom (f F y) := MorphismProperty.pullback_fst _ _ (inferInstance : IsAffineHom y)
  have hV : iSup (V F y O) = ⊤ := (f F y).iSup_preimage_eq_top hO
  have hAffV (i : Fin m) : IsAffineOpen (V F y O i) := (hAff i).preimage (f F y)
  let T₀ := T F y
  obtain ⟨k, hk, x, hxj, hxk, hxs⟩ := hExternal
  have hCross := actualNodalNormalizedConductor_externalBranch_of_component_intersection
    (q F y) e hk hxj hxk hxs
  let a := pullback.fst (actualGenericStalkCoproductMap (C F y)).fromNormalization
    (actualNodalSingularι (q F y))
  let b := pullback.snd (actualGenericStalkCoproductMap (C F y)).fromNormalization
    (actualNodalSingularι (q F y))
  let bad := actualNormalizationComponentι (q F y) e j
  let _ := actualNodalNormalizedConductor_finite (q F y) e T₀.nodal T₀.dimension.le
  have hCount : (a ⁻¹' Set.range bad).ncard = 2 := by
    exact (actualNodalNormalizedConductor_component_ncard (q F y) e T₀.nodal
      T₀.dimension.le j).trans hBranches
  have hDistinct : Set.InjOn b (a ⁻¹' Set.range bad) :=
    actualConductorBranchMap_injOn_of_two_and_external b _ hCount
      (actualNodalNormalizedConductor_fibre_ncard (q F y) e T₀.nodal T₀.dimension.le) hCross
  let fN := (actualGenericStalkCoproductMap (C F y)).fromNormalization
  let U := V F y O
  let w := v F y O A
  have huV (i k : Fin m) : IsUnit (w i k) :=
    (actualOpenFrameTransition O A i k).isUnit.map ((f F y).app (O i ⊓ O k)).hom
  let LC := (Scheme.Modules.pullback (f F y)).obj (L F)
  let AC := actualRankOneFrame_pullback O A (f F y) (Iso.refl LC) hO
  have hFrame : (fun i k => (actualOpenFrameTransition U AC i k).val) = w :=
    actualRankOneFrame_pullback_transition O A (f F y) (Iso.refl LC) hO
  let z := bad ≫ fN
  let E := Scheme.Modules.pullbackComp z (f F y)
  have hUnit : (Scheme.Modules.pullback z).obj LC ≅ unit (N F y e j) :=
    E.app (L F) ≪≫ actualForgetOnlyMarkBadCanonicalFibre_unitIso F y e j hGenus hBranches
  apply actualNodalLinePower_hasPositiveCover_of_oneTrivialNormalizedComponent (q F y)
    T₀.nodal T₀.dimension.le e j U w hV ?_ ?_ huV hDistinct ?_ hGood
  · intro i
    simpa only [top_inf_eq] using hAffV i
  · intro i k
    let _ : IsSeparated (terminal.from (C F y)) := by
      rw [← terminal.comp_from (q F y)]
      infer_instance
    let _ : IsClosedImmersion (pullback.diagonal (terminal.from (C F y))) := inferInstance
    let hDiagonal : IsAffineHom (pullback.diagonal (terminal.from (C F y))) := inferInstance
    simpa only [top_inf_eq] using @IsAffineOpen.inf (C F y) hDiagonal _ _ (hAffV i) (hAffV k)
  · intro d
    have h := actualTrivialPullbackLinePower_exists_nonvanishing_top U AC z hV hUnit d
    let Z (i : Fin m) := z ⁻¹ᵁ U i
    let H (r : ∀ i k : Fin m, Γ(C F y, U i ⊓ U k)) : Prop :=
      let v := actualZariskiGluedLine_restrictTransition U r z
      ∃ t : actualZariskiLinePowerSections Z v d,
        actualZariskiLinePowerSections_nonvanishing Z v t = ⊤
    change H (fun i k => (actualOpenFrameTransition U AC i k).val) at h
    change H w
    exact Eq.mp (congrArg H hFrame) h

set_option maxRecDepth 4800 in
set_option maxHeartbeats 5600000 in
-- The original good normalized components are supplied by the same original smooth mark.
/-- When the original smooth mark is on the two-branch rational component
with an external attachment, the pulled original canonical powers generate
on the whole geometric fibre. -/
theorem actualForgetOnlyMarkGeometricCanonical_hasPositiveCover_of_badComponentWithMark
    (hO : iSup O = ⊤) (hAff : ∀ i, IsAffineOpen (O i)) (hRange : 2 < 2 * g + 1)
    (hGenus : Module.finrank K (nativeStructureCohomology (ν F y e j ≫ q F y) 1) = 0)
    (hBranches :
      letI : IsReduced (C F y) := actualPointedPrestableGeometricFibre_isReduced F.prestable y
      letI : IsNoetherian (C F y) := actualPointedPrestableGeometricFibre_isNoetherian F.prestable y
      letI : IsProper (q F y) := (T F y).proper
      Nat.card (originalNormalizedSpecialPoints (q F y) e
        (Fin.elim0 : Fin 0 → (Spec (CommRingCat.of K) ⟶ C F y)) j) = 2)
    (hExternal : ∃ (k : Fin (n + 1)) (_ : j ≠ k) (x : C F y),
      x ∈ (e j).val ∧ x ∈ (e k).val ∧ x ∈ Set.range (actualNodalSingularι (q F y)))
    (hMark : ∃ p : Spec (CommRingCat.of K) ⟶ N F y e j,
      p ≫ ν F y e j = (cartesianStableFamily F y).prestable.marks 0)
    (hSmooth : SmoothAt (q F y)
      ((cartesianStableFamily F y).prestable.marks 0 (IsLocalRing.closedPoint K))) :
    actualZariskiLineSectionProj_hasPositiveCover (V F y O) (v F y O A) :=
  actualForgetOnlyMarkGeometricCanonical_hasPositiveCover_of_badComponent F y O A e j
    hO hAff hGenus hBranches hExternal
    (actualForgetOnlyMarkGeometricCanonical_goodComponent_hasAffinePositiveCover F y O A e j
      hO hRange hMark hSmooth)

set_option maxRecDepth 4800 in
set_option maxHeartbeats 4200000 in
-- The actual smooth marking and original normalization supply the geometric inputs.
/-- The pulled original canonical powers generate on the geometric fibre
when its original smooth mark lies on the two-branch rational component
and the original genus is at least two. -/
theorem actualForgetOnlyMarkGeometricCanonical_hasPositiveCover_of_badComponent_genusAtLeastTwo
    (hO : iSup O = ⊤) (hAff : ∀ i, IsAffineOpen (O i)) (hRange : 2 < 2 * g)
    (hGenus : Module.finrank K (nativeStructureCohomology (ν F y e j ≫ q F y) 1) = 0)
    (hBranches :
      letI : IsReduced (C F y) := actualPointedPrestableGeometricFibre_isReduced F.prestable y
      letI : IsNoetherian (C F y) := actualPointedPrestableGeometricFibre_isNoetherian F.prestable y
      letI : IsProper (q F y) := (T F y).proper
      Nat.card (originalNormalizedSpecialPoints (q F y) e
        (Fin.elim0 : Fin 0 → (Spec (CommRingCat.of K) ⟶ C F y)) j) = 2)
    (hMark :
      (cartesianStableFamily F y).prestable.marks 0 (IsLocalRing.closedPoint K) ∈ (e j).val) :
    actualZariskiLineSectionProj_hasPositiveCover (V F y O) (v F y O A) := by
  let _ : IsProper (q F y) := (T F y).proper
  obtain ⟨hLift, hSmooth⟩ :=
    actualStableFieldMark_lift_on_normalizedComponent
      (cartesianStableFamily F y) 0 (e j) hMark
  exact actualForgetOnlyMarkGeometricCanonical_hasPositiveCover_of_badComponentWithMark F y O A e j
    hO hAff (by omega) hGenus hBranches
    (actualForgetOnlyMarkBadFibre_exists_externalNode F y e j hRange hGenus hBranches)
    hLift hSmooth

end WP.AlgebraicGeometry.MarkedCurves
