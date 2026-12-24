import Papers.WP.Proof.AlgebraicGeometry.ActualIntegralFramedLinePowerUniformHomVanishing
import Papers.WP.Proof.AlgebraicGeometry.ActualNodalFramedLineEventualNativeH1

/-! The actual normalization detects canonical dual morphisms in every
logarithmic power of exponent at least two. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.Geometry.Prestable WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.Gluing
open WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.CurveGenus WP.AlgebraicGeometry.ProjectiveH1

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K] {X : Scheme.{0}}
  [IsNoetherian X] [X.IsSeparated] [IsReduced X]
  (q : X ⟶ Spec (CommRingCat.of K)) [IsProper q]
  {g : ℕ} (P : PrestableFieldFibre q g)
  {n : ℕ} (e : Fin (n + 1) ≃ IrreducibleComponent X)
  (B : ∀ x : X, ActualRelativeCanonicalModuleFrame q x)
  (L : X.Modules) {ι : Type} (O : ι → X.Opens)
  (F : ∀ i, L.over (O i) ≅ SheafOfModules.unit (X.ringCatSheaf.over (O i)))

private abbrev M := actualCanonicalModuleAtlasLine B
private abbrev H (i : X) := (B i).originalOpen
private abbrev G (i : X) := actualOpenFrame_ofScheme (actualCanonicalModuleAtlasLine_frame B i)
private abbrev u (i j : ι) : Γ(X, O i ⊓ O j) := actualOpenFrameTransition O F i j
private abbrev Power (d : ℕ) := actualZariskiGluedLine O (fun i j => u L O F i j ^ d)
private abbrev f (j : Fin (n + 1)) :=
  actualNormalizationComponentι q e j ≫ (actualGenericStalkCoproductMap X).fromNormalization
private abbrev component (j : Fin (n + 1)) :=
  actualIntegralSchemeNormalization (actualReducedCurveComponent (e j))

set_option maxRecDepth 3000 in
set_option maxHeartbeats 5200000 in
-- Carry the original line powers and canonical maps through each actual normalization.
include P in
/-- The original logarithmic powers have zero native H¹ from exponent two
when the normalized line has genuine sections with zeros and the canonical
inclusion is invertible on a dense open in every normalized component. -/
theorem actualNodalFramedLinePower_nativeH1_subsingleton_ge_two
    (hO : iSup O = ⊤) (hZero : ActualNormalizedFramedModuleHasZeroSections q e L)
    (I : M q B ⟶ L)
    (hI : ∀ j, ∃ V : (component e j).Opens,
      Dense (V : Set (component e j)) ∧
        IsIso ((Scheme.Modules.pullback (V.ι ≫ f q e j)).map I))
    (d : ℕ) (hd : 2 ≤ d) :
    Subsingleton (actualNativeAffineModuleCohomology q (Power L O F d) 1) := by
  classical
  have hH : iSup (H q B) = ⊤ := by
    apply eq_top_iff.mpr
    intro x _
    exact Opens.mem_iSup.mpr ⟨x, (B x).originalOpen_mem⟩
  let D := Power L O F d
  let E := actualFramedLinePower_overFrame L O F d
  let _ : D.IsLocallyFree := actualZariskiLinePower_locallyFree O F hO d
  let _ : D.IsQuasicoherent := inferInstance
  have hLocal (j : Fin (n + 1)) : Subsingleton
      ((Scheme.Modules.pullback (f q e j)).obj D ⟶
        (Scheme.Modules.pullback (f q e j)).obj (M q B)) := by
    let A := actualReducedCurveComponent (e j)
    let i := actualReducedCurveComponentι (e j)
    let N := actualIntegralSchemeNormalization A
    let fj := f q e j
    have hfj : fj = actualIntegralSchemeNormalizationMap A ≫ i :=
      actualNormalizationComponentι_comp_normalization q e j
    let _ : IsFinite (actualIntegralSchemeNormalizationMap A) :=
      actualIntegralSchemeNormalizationMap_finite (i ≫ q)
    let _ : IsFinite fj :=
      hfj.symm ▸ inferInstanceAs (IsFinite (actualIntegralSchemeNormalizationMap A ≫ i))
    let r := fj ≫ q
    let _ : IsProper r := inferInstance
    let _ : IsLocallyNoetherian N := LocallyOfFiniteType.isLocallyNoetherian r
    let _ : CompactSpace N := QuasiCompact.compactSpace_of_compactSpace r
    let _ : IsNoetherian N := ⟨⟩
    let Lₙ := (Scheme.Modules.pullback fj).obj L
    let Mₙ := (Scheme.Modules.pullback fj).obj (M q B)
    let Oₙ (i : ι) := fj ⁻¹ᵁ O i
    let Hₙ (i : X) := fj ⁻¹ᵁ H q B i
    let Fₙ := actualRankOneFrame_pullback O F fj (Iso.refl Lₙ) hO
    let Gₙ := actualRankOneFrame_pullback (H q B) (G q B) fj (Iso.refl Mₙ) hH
    have hOₙ : iSup Oₙ = ⊤ := fj.iSup_preimage_eq_top hO
    have hHₙ : iSup Hₙ = ⊤ := fj.iSup_preimage_eq_top hH
    let Dₙ := actualZariskiGluedLine Oₙ (fun i k => (actualOpenFrameTransition Oₙ Fₙ i k :
      Γ(N, Oₙ i ⊓ Oₙ k)) ^ d)
    obtain ⟨y, t, ht, hy⟩ := hZero j
    have hToLog : Subsingleton (Dₙ ⟶ Lₙ) :=
      actualIntegralFramedLinePower_hom_subsingleton_of_mono_into_line
        r Lₙ Oₙ Fₙ hOₙ t ht y hy (𝟙 Lₙ) d hd
    let W (k : ι × X) := Oₙ k.1 ⊓ Hₙ k.2
    have hW : iSup W = ⊤ := by
      apply eq_top_iff.mpr
      intro x _
      obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (hOₙ.symm ▸ Opens.mem_top x)
      obtain ⟨k, hk⟩ := Opens.mem_iSup.mp (hHₙ.symm ▸ Opens.mem_top x)
      exact Opens.mem_iSup.mpr ⟨(i, k), hi, hk⟩
    let Eₙ := actualFramedLinePower_overFrame Lₙ Oₙ Fₙ d
    let A₁ (k : ι × X) := (actualOpenFrame_pullbackIso (actualOpenFrame_restrict
      (show W k ≤ Oₙ k.1 from inf_le_left) (Eₙ k.1))).symm
    let A₂ (k : ι × X) := (actualOpenFrame_pullbackIso (actualOpenFrame_restrict
      (show W k ≤ Hₙ k.2 from inf_le_right) (Gₙ k.2))).symm
    obtain ⟨V, hDense, hV⟩ := hI j
    let _ : NoetherianSpace ↥V.toScheme :=
      V.ι.isOpenEmbedding.isEmbedding.isInducing.noetherianSpace
    let _ : QuasiCompact V.ι := ⟨fun _ _ _ ↦ NoetherianSpace.isCompact _⟩
    let J := (Scheme.Modules.pullback fj).map I
    let F₀ := Scheme.Modules.pullback V.ι
    let _ : IsIso (F₀.map J) :=
      (NatIso.isIso_map_iff (Scheme.Modules.pullbackComp V.ι fj) I).mpr hV
    have hToCan : Subsingleton (Dₙ ⟶ Mₙ) := by
      refine ⟨fun a b => ?_⟩
      apply actualDenseOpen_detects_framedModuleMaps V hDense Dₙ Mₙ W hW A₁ A₂
      apply (cancel_mono (F₀.map J)).mp
      rw [← F₀.map_comp, ← F₀.map_comp, hToLog.elim (a ≫ J) (b ≫ J)]
    let T := actualZariskiLinePower_pullbackIso O F fj hO d
    have hU : (fun i k => (actualOpenFrameTransition Oₙ Fₙ i k : Γ(N, Oₙ i ⊓ Oₙ k))) =
        actualZariskiGluedLine_restrictTransition O (u L O F) fj :=
      actualRankOneFrame_pullback_transition O F fj (Iso.refl Lₙ) hO
    let T' := T ≪≫ eqToIso (congrArg (fun v => actualZariskiGluedLine Oₙ
      (fun i k => v i k ^ d)) hU.symm)
    exact ⟨fun a b => (cancel_epi T'.inv).mp (hToCan.elim (T'.inv ≫ a) (T'.inv ≫ b))⟩
  let W (k : ι × X) := O k.1 ⊓ H q B k.2
  have hW : iSup W = ⊤ := by
    apply eq_top_iff.mpr
    intro x _
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (hO.symm ▸ Opens.mem_top x)
    exact Opens.mem_iSup.mpr ⟨(i, x), hi, (B x).originalOpen_mem⟩
  let A₁ (k : ι × X) := (actualOpenFrame_pullbackIso (actualOpenFrame_restrict
    (show W k ≤ O k.1 from inf_le_left) (E k.1))).symm
  let A₂ (k : ι × X) := (actualOpenFrame_pullbackIso (actualOpenFrame_restrict
    (show W k ≤ H q B k.2 from inf_le_right) (G q B k.2))).symm
  have hMap : Subsingleton (D ⟶ M q B) := by
    refine ⟨fun a b => ?_⟩
    apply actualCurveNormalizedComponents_detect_framedMaps q e D (M q B) W hW A₁ A₂
    intro j
    rw [← actualNormalizationComponentι_comp_normalization q e j]
    exact (hLocal j).elim _ _
  apply actualPrestableCanonicalHomSubsingleton_nativeH1 q P B D O E hO
  exact ⟨fun a b => (globalHomEquiv X D (M q B)).injective (hMap.elim _ _)⟩

end WP.AlgebraicGeometry.MarkedCurves
