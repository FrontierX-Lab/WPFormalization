import Papers.WP.Proof.AlgebraicGeometry.ActualIntegralFramedLinePowerHomVanishing
import Papers.WP.Proof.AlgebraicGeometry.ActualNodalFramedLinePositiveCoverFromZeroSections
import Papers.WP.Proof.AlgebraicGeometry.ActualCanonicalGlobalHomLaurentDual

/-! The original native H¹ vanishes eventually once true
normalized line sections with a zero saturate all dual morphisms. -/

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
private abbrev power (d : ℕ) := actualZariskiGluedLine O (fun i j => u L O F i j ^ d)
private abbrev f (j : Fin (n + 1)) :=
  actualNormalizationComponentι q e j ≫ (actualGenericStalkCoproductMap X).fromNormalization

set_option maxRecDepth 2600 in
set_option maxHeartbeats 4200000 in
-- The original twisted duality reads the section bounds on every actual normalized component.
include P in
/-- Sections with a genuine zero on each actual normalized
component force eventual native first cohomology vanishing of the
original powers, given finite true normalized canonical sections. -/
theorem exists_actualNodalFramedLinePower_nativeH1_subsingleton
    (hO : iSup O = ⊤) (hAff : ∀ i, IsAffineOpen (O i))
    (hZero : ActualNormalizedFramedModuleHasZeroSections q e L)
    (hFinite : ∀ j : Fin (n + 1),
      Module.Finite K (((affineGroundModuleSheafFunctor (f q e j ≫ q)).obj
        ((Scheme.Modules.pullback (f q e j)).obj (M q B))).obj.obj (op ⊤))) :
    ∃ m : ℕ, ∀ d : ℕ, m ≤ d →
      Subsingleton (actualNativeAffineModuleCohomology q (power L O F d) 1) := by
  classical
  have hH : iSup (H q B) = ⊤ := by
    apply eq_top_iff.mpr
    intro x _
    exact Opens.mem_iSup.mpr ⟨x, (B x).originalOpen_mem⟩
  have hLocal (j : Fin (n + 1)) : ∃ m : ℕ, ∀ d : ℕ, m ≤ d →
      Subsingleton ((Scheme.Modules.pullback (f q e j)).obj (power L O F d) ⟶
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
    let _ : N.IsSeparated := ⟨by rw [← terminal.comp_from r]; infer_instance⟩
    let LN := (Scheme.Modules.pullback fj).obj L
    let MN := (Scheme.Modules.pullback fj).obj (M q B)
    let ON (i : ι) := fj ⁻¹ᵁ O i
    let HN (i : X) := fj ⁻¹ᵁ H q B i
    let FN := actualRankOneFrame_pullback O F fj (Iso.refl LN) hO
    let GN := actualRankOneFrame_pullback (H q B) (G q B) fj (Iso.refl MN) hH
    let _ := hFinite j
    obtain ⟨y, t, ht, hy⟩ := hZero j
    obtain ⟨m, hm⟩ := exists_actualIntegralFramedLinePower_hom_subsingleton
      r LN MN ON HN FN GN (fj.iSup_preimage_eq_top hO) (fj.iSup_preimage_eq_top hH)
      (fun i => (hAff i).preimage fj) (fun i => (B i).originalOpen_isAffine.preimage fj)
      t ht y hy
    refine ⟨m, fun d hd => ?_⟩
    let E := actualZariskiLinePower_pullbackIso O F fj hO d
    have hU : (fun i k => (actualOpenFrameTransition ON FN i k : Γ(N, ON i ⊓ ON k))) =
        actualZariskiGluedLine_restrictTransition O (u L O F) fj :=
      actualRankOneFrame_pullback_transition O F fj (Iso.refl LN) hO
    let E' := E ≪≫ eqToIso (congrArg (fun v => actualZariskiGluedLine ON
      (fun i k => v i k ^ d)) hU.symm)
    have hSub := hm d hd
    exact ⟨fun a b => (cancel_epi E'.inv).mp (hSub.elim (E'.inv ≫ a) (E'.inv ≫ b))⟩
  choose bound hBound using hLocal
  let m := Finset.univ.sup bound
  refine ⟨m, fun d hd => ?_⟩
  let D := power L O F d
  let _ : D.IsLocallyFree := actualZariskiLinePower_locallyFree O F hO d
  let _ : D.IsQuasicoherent := inferInstance
  let E := actualFramedLinePower_overFrame L O F d
  let W (k : ι × X) := O k.1 ⊓ H q B k.2
  have hW : iSup W = ⊤ := by
    apply eq_top_iff.mpr
    intro x _
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (hO.symm ▸ Opens.mem_top x)
    exact Opens.mem_iSup.mpr ⟨(i,x), hi, (B x).originalOpen_mem⟩
  let A₁ (k : ι × X) := (actualOpenFrame_pullbackIso (actualOpenFrame_restrict
    (show W k ≤ O k.1 from inf_le_left) (E k.1))).symm
  let A₂ (k : ι × X) := (actualOpenFrame_pullbackIso (actualOpenFrame_restrict
    (show W k ≤ H q B k.2 from inf_le_right) (G q B k.2))).symm
  have hMap : Subsingleton (D ⟶ M q B) := by
    refine ⟨fun a b => ?_⟩
    apply actualCurveNormalizedComponents_detect_framedMaps q e D (M q B) W hW A₁ A₂
    intro j
    rw [← actualNormalizationComponentι_comp_normalization q e j]
    have hmj : bound j ≤ m := Finset.le_sup (f := bound) (Finset.mem_univ j)
    exact (hBound j d (hmj.trans hd)).elim _ _
  apply actualPrestableCanonicalHomSubsingleton_nativeH1 q P B D O E hO
  exact ⟨fun a b => (globalHomEquiv X D (M q B)).injective (hMap.elim _ _)⟩

end WP.AlgebraicGeometry.MarkedCurves
