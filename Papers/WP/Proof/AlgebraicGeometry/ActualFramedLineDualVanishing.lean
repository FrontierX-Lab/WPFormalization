import Papers.WP.Proof.AlgebraicGeometry.ActualIntegralFramedLinePowerHomVanishing
import Papers.WP.Proof.AlgebraicGeometry.ActualNormalizedPositiveGenusLogarithmicZero

/-! A nonzero logarithmic section with an actual rational zero excludes
the dual logarithmic differential on the original normalized curve. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus WP.Geometry.GroundSections
open WP.Geometry.SectionConormal
open WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.UnitPullback
open WP.Geometry.ModuleHomSheaf.Pullback WP.Geometry.ModuleHomSheaf.LineFrame

namespace WP.AlgebraicGeometry.MarkedCurves

private abbrev unitLine (X : Scheme.{0}) := SheafOfModules.unit X.ringCatSheaf
private abbrev frameUnit {X : Scheme.{0}} (U : X.Opens) :=
  SheafOfModules.unit (X.ringCatSheaf.over U)

private theorem unitMap_zero_of_rational_zero
    {K : Type} [Field K] {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of K))
    (hConst : Function.Surjective (constants q)) (p : Spec (CommRingCat.of K) ⟶ X)
    (hp : p ≫ q = 𝟙 _) (u : unitLine X ⟶ unitLine X)
    (hu : (Scheme.Modules.pullback p).map u = 0) : u = 0 := by
  have hSurj : Function.Surjective q.appTop := by
    intro x
    obtain ⟨c, hc⟩ := hConst x
    exact ⟨(Scheme.ΓSpecIso (CommRingCat.of K)).inv c, hc⟩
  have hSq : q.appTop ≫ p.appTop = 𝟙 _ := by
    rw [← Scheme.Hom.comp_appTop, hp, Scheme.Hom.id_appTop]
  have hRetraction (x : Γ(Spec (CommRingCat.of K), ⊤)) : p.appTop (q.appTop x) = x :=
    ConcreteCategory.congr_hom hSq x
  have hInj : Function.Injective p.appTop := by
    intro x y h
    obtain ⟨r, rfl⟩ := hSurj x
    obtain ⟨s, rfl⟩ := hSurj y
    rw [hRetraction, hRetraction] at h
    exact congrArg (fun a => q.appTop a) h
  have hZero : p.appTop (unitCoefficient u) = 0 := by
    rw [← unitCoefficient_pullback, hu, zero_comp, comp_zero]
    simp [unitCoefficient]
  have hc : unitCoefficient u = 0 := hInj (hZero.trans (map_zero p.appTop.hom).symm)
  apply (actualGlobalUnitSectionEquiv (unitLine X)).injective
  rw [actualGlobalUnitSectionEquiv_apply, actualGlobalUnitSectionEquiv_apply]
  change unitCoefficient u = unitCoefficient (0 : unitLine X ⟶ unitLine X)
  rw [hc]
  simp [unitCoefficient]

set_option maxHeartbeats 1300000 in
-- The coefficient product is computed in a nonempty integral open of the actual curve.
/-- A genuine nonzero section of a framed line, vanishing at a rational point,
makes every actual map from that line to the unit module zero. -/
theorem actualFramedLineHomUnit_subsingleton_of_section_zero
    {K : Type} [Field K] {X : Scheme.{0}} [IsIntegral X] [IsNoetherian X]
    (q : X ⟶ Spec (CommRingCat.of K)) (hConst : Function.Surjective (constants q))
    (L : X.Modules) {ι : Type} (O : ι → X.Opens) (hO : iSup O = ⊤)
    (F : ∀ i, L.over (O i) ≅ frameUnit (O i))
    (p : Spec (CommRingCat.of K) ⟶ X) (hp : p ≫ q = 𝟙 _)
    (t : unitLine X ⟶ L) (ht : t ≠ 0) (hZero : (Scheme.Modules.pullback p).map t = 0) :
    Subsingleton (L ⟶ unitLine X) := by
  let x := p (IsLocalRing.closedPoint K)
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (hO.symm ▸ Opens.mem_top x)
  let W := O i
  let : Nonempty W := ⟨⟨x, hi⟩⟩
  let : NoetherianSpace ↥W.toScheme := W.ι.isOpenEmbedding.isEmbedding.isInducing.noetherianSpace
  let : QuasiCompact W.ι := ⟨fun _ _ _ => NoetherianSpace.isCompact _⟩
  have hDense : Dense (W : Set X) := W.isOpen.dense ⟨x, hi⟩
  let a : L.over W ≅ frameUnit W := F i
  let b : (unitLine X).over W ≅ frameUnit W := Iso.refl _
  let A (j : ι) := (actualOpenFrame_pullbackIso (F j)).symm
  let B (j : ι) := (unitPullbackIso (O j).ι).symm
  have hSection : actualOpenFrameSections a le_rfl
      (Scheme.Modules.Hom.app t W (1 : Γ(X, W))) ≠ 0 := by
    intro hc
    have hProduct := actualSingleFrameMorphismCoefficient_comp W b a (𝟙 (unitLine X)) t
    rw [Category.id_comp, hc] at hProduct
    have hUnit : actualOpenFrameSections b le_rfl
        (Scheme.Modules.Hom.app (𝟙 (unitLine X)) W (1 : Γ(X, W))) ≠ 0 := by
      change actualOpenFrameSections b le_rfl (1 : Γ(X, W)) ≠ 0
      intro hz
      apply (one_ne_zero : (1 : Γ(X, W)) ≠ 0)
      exact (actualOpenFrameSections b le_rfl).injective (hz.trans (map_zero _).symm)
    apply ht
    exact actualSingleFrameMorphism_eq_zero_of_coefficient_zero W hDense b a O hO B A t
      ((mul_eq_zero.mp hProduct.symm).resolve_left hUnit)
  have hMap (u : L ⟶ unitLine X) : u = 0 := by
    have hPull : (Scheme.Modules.pullback p).map (t ≫ u) = 0 := by
      rw [Functor.map_comp, hZero, zero_comp]
    have hc := unitMap_zero_of_rational_zero q hConst p hp (t ≫ u) hPull
    have hProduct := actualSingleFrameMorphismCoefficient_comp W a b t u
    rw [hc] at hProduct
    have hLeft : actualOpenFrameSections b le_rfl
        (Scheme.Modules.Hom.app (0 : unitLine X ⟶ unitLine X) W (1 : Γ(X, W))) = 0 := by
      change actualOpenFrameSections b le_rfl 0 = 0
      exact map_zero _
    rw [hLeft] at hProduct
    exact actualSingleFrameMorphism_eq_zero_of_coefficient_zero W hDense a b O hO A B u
      ((mul_eq_zero.mp hProduct.symm).resolve_left hSection)
  exact ⟨fun a b => (hMap a).trans (hMap b).symm⟩


section Normalized

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K] {X : Scheme.{0}}
  [IsReduced X] [IsNoetherian X] (q : X ⟶ Spec (CommRingCat.of K)) [IsProper q]
  {m n : ℕ} (e : Fin (n + 1) ≃ IrreducibleComponent X)
  (s : Fin m → (Spec (CommRingCat.of K) ⟶ X)) (j : Fin (n + 1))

private abbrev N (i : Fin (n + 1)) :=
  actualIntegralSchemeNormalization (actualReducedCurveComponent (e i))
private abbrev r :=
  actualIntegralSchemeNormalizationMap (actualReducedCurveComponent (e j)) ≫
    actualReducedCurveComponentι (e j) ≫ q

set_option maxRecDepth 2400 in
set_option maxHeartbeats 1800000 in
-- Keep both actual local frames when passing to the logarithmic Hom module.
/-- The actual logarithmic line on a positive-genus normalized component has
zero dual sections if the genus is at least two or there is a special point. -/
theorem actualNormalizedLogarithmicHomUnit_subsingleton_of_positive_genus
    (hMark : ∀ k, s k ≫ q = 𝟙 _) (hNodal : AtWorstNodal q)
    (hDim : topologicalKrullDim X ≤ 1)
    (hG : 2 ≤ Module.finrank K (nativeStructureCohomology (r q e j) 1) ∨
      (0 < Module.finrank K (nativeStructureCohomology (r q e j) 1) ∧
        (originalNormalizedSpecialPoints q e s j).Nonempty)) :
    let _ := actualNormalizedComponent_isSeparated q e j hNodal
    let C := actualNormalizedComponentCanonicalModuleFrame q e j hNodal
    let D := actualNormalizedComponentSpecialDivisorι q e s j hMark
    Subsingleton (homSheaf (N e j) (ideal D) (actualCanonicalModuleAtlasLine C) ⟶
      unitLine (N e j)) := by
  let _ := actualNormalizedComponent_isSeparated q e j hNodal
  let P := actualNormalizedComponentPrestableFieldFibre q e j hNodal
  let : IsProper (r q e j) := P.proper
  let : IsLocallyNoetherian (N e j) := LocallyOfFiniteType.isLocallyNoetherian (r q e j)
  let : CompactSpace ↥(N e j) := QuasiCompact.compactSpace_of_compactSpace (r q e j)
  let : IsNoetherian (N e j) := ⟨⟩
  let C := actualNormalizedComponentCanonicalModuleFrame q e j hNodal
  let D := actualNormalizedComponentSpecialDivisorι q e s j hMark
  let I := ideal D
  let M := actualCanonicalModuleAtlasLine C
  let L := homSheaf (N e j) I M
  change Subsingleton (L ⟶ unitLine (N e j))
  have hZ : Nonempty (ActualLineRationalZero (r q e j) L) := by
    rcases hG with hg | ⟨hg, hSpecial⟩
    · let : JacobsonSpace ↥(N e j) := LocallyOfFiniteType.jacobsonSpace (r q e j)
      obtain ⟨x, _, hx⟩ := nonempty_inter_closedPoints (Z := Set.univ (α := N e j))
        Set.univ_nonempty isClosed_univ.isLocallyClosed
      let y := pointOfClosedPoint (r q e j) x hx
      have hy : y ≫ r q e j = 𝟙 _ := pointOfClosedPoint_comp (r q e j) x hx
      obtain ⟨t, ht, hz⟩ :=
        exists_actualNormalizedLogarithmicSection_zeroAtRationalPoint_of_genus_ge_two
          q e s j hMark hNodal hDim hg y hy
      exact ⟨⟨y, hy, t, ht, hz⟩⟩
    · obtain ⟨y, hy⟩ := hSpecial
      have hv : Sigma.ι (N e) j ≫ actualReducedCurveComponentNormalizationMap e ≫ q =
          r q e j := by
        rw [← Category.assoc, actualReducedCurveComponentNormalizationMap,
          Sigma.ι_comp_desc, Category.assoc]
      have hy' : y ≫ r q e j = 𝟙 _ := by
        have h := hy.1
        change y ≫ (Sigma.ι (N e) j ≫ actualReducedCurveComponentNormalizationMap e) ≫ q =
          𝟙 _ at h
        simpa only [Category.assoc, hv] using h
      obtain ⟨t, ht, hz⟩ :=
        exists_actualNormalizedLogarithmicSection_zeroAtSpecialPoint_of_positive_genus
          q e s j hMark hNodal hDim hg y hy
      exact ⟨⟨y, hy', t, ht, hz⟩⟩
  choose U hU F using actualNormalizedComponentSpecialDivisorIdeal_rankOneFrames q e s j
    hMark hNodal hDim
  let U₀ (x : N e j) := (U x).val
  have hU₀ : iSup U₀ = ⊤ := by
    apply eq_top_iff.mpr
    intro x _
    exact Opens.mem_iSup.mpr ⟨x, hU x⟩
  let W (x : N e j) := U₀ x ⊓ (C x).originalOpen
  have hW : iSup W = ⊤ := by
    apply eq_top_iff.mpr
    intro x _
    exact Opens.mem_iSup.mpr ⟨x, hU x, (C x).originalOpen_mem⟩
  let frames (x : N e j) : L.over (W x) ≅ frameUnit (W x) := by
    let w := (W x).ι
    let a := actualOpenFrame_restrict (show W x ≤ U₀ x from inf_le_left) (F x).some
    let b := actualOpenFrame_restrict (show W x ≤ (C x).originalOpen from inf_le_right)
      (actualOpenFrame_ofScheme (actualCanonicalModuleAtlasLine_frame C x))
    let cmp := comparison w I M
    let : IsIso cmp :=
      comparison_isIso_of_unit_frames (N e j) I M w U₀ hU₀ (fun z => (F z).some)
    exact actualOpenFrame_ofScheme ((Scheme.Modules.restrictFunctorIsoPullback w).app L ≪≫
      asIso cmp ≪≫ homIso (W x).toScheme (actualOpenFrame_pullbackIso a)
        (actualOpenFrame_pullbackIso b) ≪≫ homUnitIso (W x).toScheme (unitLine (W x).toScheme))
  obtain ⟨z⟩ := hZ
  exact actualFramedLineHomUnit_subsingleton_of_section_zero (r q e j) P.constants.surjective
    L W hW frames z.point z.point_over z.value z.value_ne_zero z.value_pullback_zero

end Normalized

end WP.AlgebraicGeometry.MarkedCurves
