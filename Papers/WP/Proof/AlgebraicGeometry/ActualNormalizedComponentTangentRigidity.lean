import Papers.WP.Proof.AlgebraicGeometry.ActualSmoothCartierDualNumberTriviality
import Papers.WP.Proof.AlgebraicGeometry.ActualNormalizedComponentDualNumberDisplacement
import Papers.WP.Proof.AlgebraicGeometry.ActualFramedLineDualVanishing

/-! A positive-genus original normalized component has no marked
infinitesimal automorphisms when its actual logarithmic degree is positive. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace TrivSqZeroExt
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus WP.Geometry.GroundSections
open WP.Geometry.SectionConormal Scheme.IdealSheafData
open WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.UnitPullback
open WP.Geometry.ModuleHomSheaf.Pullback WP.Geometry.ModuleHomSheaf.LineFrame
open scoped DualNumber

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K] {X : Scheme.{0}}
  [IsReduced X] [IsNoetherian X] (q : X ⟶ Spec (CommRingCat.of K)) [IsProper q]
  {m n : ℕ} (e : Fin (n + 1) ≃ IrreducibleComponent X)
  (s : Fin m → (Spec (CommRingCat.of K) ⟶ X)) (j : Fin (n + 1))

private abbrev N (i : Fin (n + 1)) :=
  actualIntegralSchemeNormalization (actualReducedCurveComponent (e i))
private abbrev v := Sigma.ι (N e) j ≫ actualReducedCurveComponentNormalizationMap e
private abbrev r := actualIntegralSchemeNormalizationMap (actualReducedCurveComponent (e j)) ≫
  actualReducedCurveComponentι (e j) ≫ q
private abbrev base := Spec.algebraMap K K[ε]
private abbrev Q := pullback (r q e j) (base (K := K))

omit [IsAlgClosed K] [CharZero K] [AlgebraicGeometry.IsReduced X]
  [AlgebraicGeometry.IsNoetherian X] [IsProper q] in
private theorem component_over : v e j ≫ q = r q e j := by
  rw [v, actualReducedCurveComponentNormalizationMap, Sigma.ι_comp_desc, Category.assoc]

omit [IsAlgClosed K] in
private theorem special_over (p : originalNormalizedSpecialPoints q e s j) :
    p.val ≫ r q e j = 𝟙 _ := by
  have hp := p.property.1
  change p.val ≫ (v e j ≫ q) = 𝟙 _ at hp
  rw [component_over q e j] at hp
  exact hp

private abbrev I (hMark : ∀ k, s k ≫ q = 𝟙 _) :=
  vanishingIdeal (actualNormalizedComponentSpecialLocus q e s j hMark)

private abbrev δ (hMark : ∀ k, s k ≫ q = 𝟙 _) := (I q e s j hMark).subschemeι

private theorem locallyFree_of_rankOneFrames {Z : Scheme.{0}} (G : Z.Modules)
    (U : Z → Z.Opens) (hU : iSup U = ⊤)
    (F : ∀ z, G.over (U z) ≅ SheafOfModules.unit (Z.ringCatSheaf.over (U z))) :
    G.IsLocallyFree := by
  let a (z : Z) : SheafOfModules.free (R := Z.ringCatSheaf.over (U z)) PUnit ≅ G.over (U z) :=
    coproductUniqueIso (fun _ : PUnit ↦ SheafOfModules.unit (Z.ringCatSheaf.over (U z))) ≪≫
      (F z).symm
  let B : SheafOfModules.LocalGeneratorsData G :=
    { I := Z
      X := U
      coversTop := (Opens.coversTop_iff Z U).mpr hU
      generators z := (SheafOfModules.free.generatingSections PUnit).ofEpi (a z).hom }
  have hB : B.IsLocallyFreeData := by
    constructor
    intro z
    change IsIso (((SheafOfModules.free.generatingSections PUnit).ofEpi (a z).hom).π)
    rw [SheafOfModules.GeneratingSections.ofEpi_π, SheafOfModules.free.generatingSections_π]
    erw [Category.id_comp]
    exact (a z).isIso_hom
  exact B.isLocallyFree

set_option maxRecDepth 2700 in
set_option maxHeartbeats 3200000 in
-- Use the genuine special divisor, canonical frame and selected original affine subopens.
/-- An original smooth normalized component of genus at least two, or of
positive genus with a special point, has trivial first-order automorphisms
fixing its original special points and the original closed fibre. -/
theorem actualNormalizedComponentDualNumberAutomorphism_hom_eq_id_of_positive_genus
    (hMark : ∀ k, s k ≫ q = 𝟙 _) (hNodal : AtWorstNodal q)
    (hDim : topologicalKrullDim X ≤ 1)
    (hG : 2 ≤ Module.finrank K (nativeStructureCohomology (r q e j) 1) ∨
      (0 < Module.finrank K (nativeStructureCohomology (r q e j) 1) ∧
        (originalNormalizedSpecialPoints q e s j).Nonempty))
    (a : Q q e j ≅ Q q e j)
    (ha : actualDualNumberClosedFibre (r q e j) ≫ a.hom =
      actualDualNumberClosedFibre (r q e j))
    (hBase : a.hom ≫ pullback.snd (r q e j) (base (K := K)) =
      pullback.snd (r q e j) (base (K := K)))
    (hFix : ∀ p : originalNormalizedSpecialPoints q e s j,
      actualDualNumberMarkedSection (r q e j) p.val (special_over q e s j p) ≫ a.hom =
        actualDualNumberMarkedSection (r q e j) p.val (special_over q e s j p)) :
    a.hom = 𝟙 (Q q e j) := by
  let Z := N e j
  let q' := r q e j
  let : Z.IsSeparated := actualNormalizedComponent_isSeparated q e j hNodal
  let : SmoothOfRelativeDimension 1 q' :=
    actualReducedCurveComponentNormalization_smoothOfRelativeDimension q hNodal e j
  let J := I q e s j hMark
  let ι := δ q e s j hMark
  let : IsReduced J.subscheme := actualNormalizedComponentSpecialDivisor_isReduced q e s j hMark
  let C := actualNormalizedComponentCanonicalModuleFrame q e j hNodal
  let M := actualCanonicalModuleAtlasLine C
  let A := ideal ι
  let L := homSheaf Z A M
  let : A.IsLocallyFree :=
    actualNormalizedComponentSpecialDivisorIdeal_locallyFree q e s j hMark hNodal hDim
  let : A.IsQuasicoherent := inferInstance
  let : Subsingleton (L ⟶ unit Z) :=
    actualNormalizedLogarithmicHomUnit_subsingleton_of_positive_genus q e s j hMark hNodal hDim hG
  choose U hU frames using actualNormalizedComponentSpecialDivisorIdeal_rankOneFrames
    q e s j hMark hNodal hDim
  let O (z : Z) := (U z).val
  have hO : iSup O = ⊤ := by
    apply eq_top_iff.mpr
    intro z _
    exact Opens.mem_iSup.mpr ⟨z, hU z⟩
  have hAffine (z : Z) :
      ∃ V : Z.affineOpens, z ∈ V.val ∧ V.val ≤ O z ⊓ (C z).originalOpen := by
    obtain ⟨W, hW, hz, hle⟩ :=
      exists_isAffineOpen_mem_and_subset (U := O z ⊓ (C z).originalOpen)
        ⟨hU z, (C z).originalOpen_mem⟩
    exact ⟨⟨W, hW⟩, hz, hle⟩
  choose V hV hVsub using hAffine
  have hVcover : (⨆ z, (V z).val) = ⊤ := by
    apply eq_top_iff.mpr
    intro z _
    exact Opens.mem_iSup.mpr ⟨z, hV z⟩
  let f (z : Z) : L.over (V z).val ≅
      SheafOfModules.unit (Z.ringCatSheaf.over (V z).val) := by
    let w := (V z).val.ι
    let a := actualOpenFrame_restrict ((hVsub z).trans inf_le_left) (frames z).some
    let b := actualOpenFrame_restrict ((hVsub z).trans inf_le_right)
      (actualOpenFrame_ofScheme (actualCanonicalModuleAtlasLine_frame C z))
    let h := comparison w A M
    let : IsIso h := comparison_isIso_of_unit_frames Z A M w O hO (fun z => (frames z).some)
    exact actualOpenFrame_ofScheme ((Scheme.Modules.restrictFunctorIsoPullback w).app L ≪≫
      asIso h ≪≫ homIso (V z).val.toScheme (actualOpenFrame_pullbackIso a)
        (actualOpenFrame_pullbackIso b) ≪≫
      homUnitIso (V z).val.toScheme (unit (V z).val.toScheme))
  let : L.IsLocallyFree := locallyFree_of_rankOneFrames L (fun z => (V z).val) hVcover f
  let : L.IsQuasicoherent := inferInstance
  refine actualSmoothCartierDualNumberAutomorphism_hom_eq_id q' J C a ha hBase
    ?_ V id (fun z => (hVsub z).trans inf_le_right) hVcover ?_
  · exact actualNormalizedComponentDualNumber_displacement_mem_specialIdeal
      q e s j hMark a ha hBase hFix
  · intro z W hW
    exact (actualOpenFrameSections (frames z).some
      (hW.trans ((hVsub z).trans inf_le_left))).symm ≪≫ₗ
      actualClosedIdealAffineSectionsEquiv ι W

end WP.AlgebraicGeometry.MarkedCurves
