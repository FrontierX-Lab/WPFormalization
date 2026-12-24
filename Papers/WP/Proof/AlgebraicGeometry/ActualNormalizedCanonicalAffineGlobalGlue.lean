import Papers.WP.Proof.AlgebraicGeometry.ActualNormalizedCanonicalSmoothAffineData
import Papers.WP.Proof.AlgebraicGeometry.ActualFramedLineGlueFromAffineChartPaths

/-! Global conductor gluing on the actual original normalized component. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.Prestable WP.Geometry.SectionConormal
open WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.UnitPullback
open WP.Geometry.ModuleHomSheaf.Pullback

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K] {X : Scheme.{0}}
  [IsReduced X] [IsNoetherian X] [X.IsSeparated]
  (q : X ⟶ Spec (CommRingCat.of K)) [IsProper q]
  {n : ℕ} (e : Fin (n + 1) ≃ IrreducibleComponent X) (j : Fin (n + 1))

private abbrev N := actualIntegralSchemeNormalization (actualReducedCurveComponent (e j))
private abbrev v := actualIntegralSchemeNormalizationMap (actualReducedCurveComponent (e j)) ≫
  actualReducedCurveComponentι (e j)
private abbrev S := actualNodalSmoothComplement q
private abbrev s := pullback.fst (v e j) (S q).ι
private abbrev d := actualNormalizedComponentConductorι q e j

variable [(N e j).IsSeparated]
  (F : ∀ x : X, ActualRelativeCanonicalModuleFrame q x)
  (G : ∀ y : N e j, ActualRelativeCanonicalModuleFrame (v e j ≫ q) y)

private abbrev R (y : N e j) (C : ActualNormalizedCanonicalAffineNodalData q e j F G y) :=
  actualNormalizedCanonicalAffineNodalData_chartRing q e j F G y C
private abbrev u (y : N e j) (C : ActualNormalizedCanonicalAffineNodalData q e j F G y) :=
  actualNormalizedCanonicalAffineNodalData_chartMap q e j F G y C
private abbrev ℓ (y : N e j) (C : ActualNormalizedCanonicalAffineNodalData q e j F G y) :=
  actualNormalizedCanonicalAffineNodalData_principalRefinement q e j F G y C
private abbrev w (y : N e j) (C : ActualNormalizedCanonicalAffineNodalData q e j F G y) :=
  actualNormalizedCanonicalAffineNodalData_principalToSmooth q e j F G y C
private abbrev originalCanonicalPullback :=
  (Scheme.Modules.pullback (v e j)).obj (actualCanonicalModuleAtlasLine F)

set_option maxRecDepth 3000 in
set_option maxHeartbeats 4200000 in
-- Use each actual normalized affine chart and its true principal intersection with the dense open.
/-- The genuine normalized conductor comparison glues over all
original points as soon as the actual principal overlap squares
commute with the comparison on the whole smooth open. -/
theorem exists_actualNormalizedCanonicalConductorTwist_global_of_principalPaths
    (hNodal : AtWorstNodal q) (hDim : topologicalKrullDim X ≤ 1)
    (hPath : ∀ (y : N e j) (D : ActualNormalizedCanonicalAffineNodalData q e j F G y),
      let k := u q e j F G y D
      let l := ℓ q e j F G y D
      let w := w q e j F G y D
      let j₀ := s q e j
      let E := inverseImagePathIso k l j₀ w (actualNormalizedCanonicalAffineNodalData_principalToSmooth_comp q e j F G y D)
      let MF := originalCanonicalPullback q e j F
      let H := actualNormalizedComponentConductorTwist q e j (actualCanonicalModuleAtlasLine G)
      E.hom.app MF ≫ (Scheme.Modules.pullback l).map
        (actualNormalizedCanonicalAffineNodalData_sheafIso q e j F G y D hNodal hDim).hom =
          (Scheme.Modules.pullback w).map
            (actualNormalizedCanonicalConductorTwist_compareOnSmoothComplement
              q e j F G hNodal hDim).hom ≫ E.hom.app H) :
    ∃ D : ∀ y : N e j, ActualNormalizedCanonicalAffineNodalData q e j F G y,
      iSup (fun y ↦ (D y).openSet.val) = ⊤ ∧
      ∃ Ψ : originalCanonicalPullback q e j F ≅
          actualNormalizedComponentConductorTwist q e j (actualCanonicalModuleAtlasLine G),
        (∀ y, (Scheme.Modules.pullback (u q e j F G y (D y))).map Ψ.hom =
          (actualNormalizedCanonicalAffineNodalData_sheafIso q e j F G y (D y) hNodal hDim).hom) ∧
        (Scheme.Modules.pullback (s q e j)).map Ψ.hom =
          (actualNormalizedCanonicalConductorTwist_compareOnSmoothComplement
            q e j F G hNodal hDim).hom := by
  obtain ⟨D, hCover, _⟩ := exists_actualNormalizedCanonicalAffineNodalData_cover q e j F G hNodal hDim
  let Z (y : N e j) := Spec (R q e j F G y (D y))
  let k (y : N e j) := u q e j F G y (D y)
  let J := s q e j
  let P := originalCanonicalPullback q e j F
  let Q := actualNormalizedComponentConductorTwist q e j (actualCanonicalModuleAtlasLine G)
  let L₀ (y : N e j) := Spec (CommRingCat.of (Localization.Away (D y).generator))
  let l (y : N e j) := ℓ q e j F G y (D y)
  let w₀ (y : N e j) := w q e j F G y (D y)
  let η (y : N e j) := actualNormalizedCanonicalAffineNodalData_sheafIso q e j F G y (D y) hNodal hDim
  let θ := actualNormalizedCanonicalConductorTwist_compareOnSmoothComplement q e j F G hNodal hDim
  let : IsFinite (actualIntegralSchemeNormalizationMap (actualReducedCurveComponent (e j))) :=
    actualIntegralSchemeNormalizationMap_finite (actualReducedCurveComponentι (e j) ≫ q)
  let : IsProper (v e j ≫ q) := inferInstance
  let : CompactSpace (N e j) := QuasiCompact.compactSpace_of_compactSpace (v e j ≫ q)
  let : IsNoetherian (N e j) := { __ := LocallyOfFiniteType.isLocallyNoetherian (v e j ≫ q) }
  let : ∀ y, IsOpenImmersion (k y) := fun y ↦ inferInstanceAs (IsOpenImmersion (u q e j F G y (D y)))
  let : ∀ y, IsOpenImmersion (l y) := fun y ↦
    Scheme.isOpenImmersion_SpecMap_localizationAway (R := R q e j F G y (D y)) (D y).generator
  have hK (y : N e j) : (k y).opensRange = (D y).openSet.val := by
    let Y := (D y).openSet.val.toScheme
    let : IsAffine Y := (D y).openSet.property
    have hk : k y = Y.isoSpec.inv ≫ (D y).openSet.val.ι := rfl
    have hO : (Y.isoSpec.inv ≫ (D y).openSet.val.ι).opensRange = (D y).openSet.val := by
      rw [Scheme.Hom.opensRange_comp_of_isIso, Scheme.Opens.opensRange_ι]
    apply SetLike.coe_injective
    change Set.range (k y) = ((D y).openSet.val : Set (N e j))
    exact (congrArg (fun f : Z y ⟶ N e j ↦ Set.range f) hk).trans
      (congrArg (fun V : (N e j).Opens ↦ (V : Set (N e j))) hO)
  have hCov : iSup (fun y ↦ (k y).opensRange) = ⊤ := by simpa only [hK] using hCover
  have hI (y : N e j) : Set.range (l y ≫ k y) = (((k y).opensRange ⊓ J.opensRange : (N e j).Opens) : Set (N e j)) := by
    let E := actualNormalizedCanonicalAffineNodalData_smoothOverlap q e j F G y (D y)
    let p := pullback.fst (k y) J
    have he : E.hom ≫ p = l y := actualNormalizedCanonicalAffineNodalData_smoothOverlap_hom_fst q e j F G y (D y)
    have hPre : (l y).opensRange = (k y) ⁻¹ᵁ J.opensRange := by
      have hP : (E.hom ≫ p).opensRange = (k y) ⁻¹ᵁ J.opensRange := by
        rw [Scheme.Hom.opensRange_comp_of_isIso, Scheme.Hom.opensRange_pullbackFst]
      apply SetLike.coe_injective
      change Set.range (l y) = (((k y) ⁻¹ᵁ J.opensRange : (Z y).Opens) : Set (Z y))
      exact (congrArg (fun f : L₀ y ⟶ Z y ↦ Set.range f) he.symm).trans
        (congrArg (fun V : (Z y).Opens ↦ (V : Set (Z y))) hP)
    rw [← Scheme.Hom.coe_opensRange, Scheme.Hom.opensRange_comp, hPre,
      Scheme.Hom.image_preimage_eq_opensRange_inf]
  have hDense : Dense (J.opensRange : Set (N e j)) := by
    let y : N e j := Classical.choice (inferInstance : Nonempty (N e j))
    let Y := (D y).openSet.val.toScheme
    let E := R q e j F G y (D y)
    let : IsAffine Y := (D y).openSet.property
    let : Nonempty Y := ⟨⟨y, (D y).point_mem⟩⟩
    let : IsIntegral Y := isIntegral_of_isOpenImmersion (D y).openSet.val.ι
    let : IsDomain E := inferInstance
    let : Nonempty (Spec E) := ⟨Y.isoSpec.hom ⟨y, (D y).point_mem⟩⟩
    have hNZ : (D y).generator ≠ 0 := isRegular_iff_ne_zero'.mp (D y).regular
    have h₀ : (l y).opensRange = PrimeSpectrum.basicOpen (D y).generator :=
      Scheme.Hom.opensRange_localizationAway (R := E) _
    have hne : (l y).opensRange ≠ ⊥ := fun he ↦
      hNZ ((PrimeSpectrum.basicOpen_eq_bot_iff _).mp (h₀.symm.trans he)).eq_zero
    have hn : (((l y).opensRange : (Spec E).Opens) : Set (Spec E)).Nonempty :=
      Set.nonempty_iff_ne_empty.mpr fun h ↦ hne (SetLike.coe_injective h)
    obtain ⟨_, z, _⟩ := hn
    exact J.opensRange.isOpen.dense ⟨J (w₀ y z), ⟨w₀ y z, rfl⟩⟩
  let a (y : N e j) : unit (Z y) ≅ (Scheme.Modules.pullback (k y)).obj P :=
    actualNormalizedCanonicalAffineNodalData_chartMapFrame q e j F G y (D y)
  let b (y : N e j) : unit (Z y) ≅ (Scheme.Modules.pullback (k y)).obj Q := a y ≪≫ η y
  refine ⟨D, hCover, ?_⟩
  exact actualFramedLineIso_glue_of_denseAffineChartPaths Z k J hDense hCov a b η θ L₀ l w₀
    (fun y ↦ actualNormalizedCanonicalAffineNodalData_principalToSmooth_comp q e j F G y (D y)) hI (fun y ↦ hPath y (D y))

set_option maxRecDepth 2350 in
set_option maxHeartbeats 2250000 in
-- The chartwise actual principal paths are the already verified canonical conductor comparisons.
/-- The true global normalized canonical conductor isomorphism on the
original component recovers each genuine affine chart and the whole
original smooth open comparison. -/
theorem exists_actualNormalizedCanonicalConductorTwist_global
    (hNodal : AtWorstNodal q) (hDim : topologicalKrullDim X ≤ 1) :
    ∃ D : ∀ y : N e j, ActualNormalizedCanonicalAffineNodalData q e j F G y,
      iSup (fun y ↦ (D y).openSet.val) = ⊤ ∧
      ∃ Ψ : originalCanonicalPullback q e j F ≅
          actualNormalizedComponentConductorTwist q e j (actualCanonicalModuleAtlasLine G),
        (∀ y, (Scheme.Modules.pullback (u q e j F G y (D y))).map Ψ.hom =
          (actualNormalizedCanonicalAffineNodalData_sheafIso q e j F G y (D y) hNodal hDim).hom) ∧
        (Scheme.Modules.pullback (s q e j)).map Ψ.hom =
          (actualNormalizedCanonicalConductorTwist_compareOnSmoothComplement
            q e j F G hNodal hDim).hom :=
  exists_actualNormalizedCanonicalConductorTwist_global_of_principalPaths q e j F G hNodal hDim
    (fun y D ↦ actualNormalizedCanonicalAffineNodalData_smoothOverlap_twistPath_of_numerator
      q e j F G y D hNodal hDim
      (actualNormalizedCanonicalAffineNodalData_smoothOverlap_numeratorPath q e j F G y D hNodal hDim))

end WP.AlgebraicGeometry.MarkedCurves
