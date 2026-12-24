import Papers.WP.Proof.AlgebraicGeometry.ActualNormalizedComponentCanonicalFrames
import Papers.WP.Proof.AlgebraicGeometry.ActualNormalizedSpecialDivisorIdealFrames
import Papers.WP.Proof.AlgebraicGeometry.ActualCanonicalAtlasSchemeIso
import Papers.WP.Proof.AlgebraicGeometry.ActualCartierIdealLocalEquations
import Papers.WP.Proof.AlgebraicGeometry.ActualReducedClosedSubschemeIsoTransport
import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteReducedSchemeRationalPoints
import Papers.WP.Proof.AlgebraicGeometry.ActualIntegralFramedLinePowerHomVanishing
import Papers.WP.Proof.Geometry.LocallyFreeModuleHomPullbackIso

/-! An original normalized-component automorphism preserves its actual logarithmic line. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.AlgebraicGeometry WP.Geometry.Prestable WP.Geometry.SectionConormal
open WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.Pullback
open WP.Geometry.ModuleHomSheaf.LineFrame Scheme.IdealSheafData
open WP.Geometry.ModuleHomSheaf.UnitPullback

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] [hAlg : IsAlgClosed K] [hChar : CharZero K] {X : Scheme.{0}}
  [hRed : IsReduced X] [hNoeth : IsNoetherian X] (q : X ⟶ Spec (CommRingCat.of K))
  [hProper : IsProper q]
  {m n : ℕ} (e : Fin (n + 1) ≃ IrreducibleComponent X)
  (s : Fin m → (Spec (CommRingCat.of K) ⟶ X)) (j : Fin (n + 1))

private abbrev N := actualIntegralSchemeNormalization (actualReducedCurveComponent (e j))
private abbrev r := actualIntegralSchemeNormalizationMap (actualReducedCurveComponent (e j)) ≫
  actualReducedCurveComponentι (e j) ≫ q
private abbrev δ (hMark : ∀ k, s k ≫ q = 𝟙 _) :=
  actualNormalizedComponentSpecialDivisorι q e s j hMark

include hAlg hChar hRed hNoeth hProper in
private theorem separated (hNodal : AtWorstNodal q) : (N e j).IsSeparated := by
  let : IsProper (r q e j) := (actualNormalizedComponentPrestableFieldFibre q e j hNodal).proper
  exact ⟨by rw [← terminal.comp_from (r q e j)]; infer_instance⟩

/-- The actual logarithmic line on the original normalized component. -/
abbrev actualNormalizedLogarithmicLine (hMark : ∀ k, s k ≫ q = 𝟙 _) (hNodal : AtWorstNodal q) :
    (N e j).Modules := by
  let : (N e j).IsSeparated := separated q e j hNodal
  exact homSheaf (N e j) (ideal (δ q e s j hMark))
    (actualCanonicalModuleAtlasLine (actualNormalizedComponentCanonicalModuleFrame q e j hNodal))

private abbrev logLine := actualNormalizedLogarithmicLine q e s j

include hAlg hChar hRed hNoeth hProper in
/-- Fixing the original normalized rational special points preserves the
range of the original finite reduced branch-and-mark divisor. -/
theorem actualNormalizedSpecialDivisor_range_eq_of_fixingPoints
    (hMark : ∀ k, s k ≫ q = 𝟙 _) (hNodal : AtWorstNodal q)
    (hDim : topologicalKrullDim X ≤ 1) (a : N e j ⟶ N e j)
    (hFix : ∀ p ∈ originalNormalizedSpecialPoints q e s j, p ≫ a = p) :
    Set.range (δ q e s j hMark) = Set.range (δ q e s j hMark ≫ a) := by
  let D := actualNormalizedComponentSpecialDivisor q e s j hMark
  let i := δ q e s j hMark
  let Y := fun j => actualIntegralSchemeNormalization (actualReducedCurveComponent (e j))
  let ν := Sigma.ι Y j ≫ actualReducedCurveComponentNormalizationMap e
  have hν : ν ≫ q = r q e j := by
    dsimp only [ν]
    rw [actualReducedCurveComponentNormalizationMap, Sigma.ι_comp_desc, Category.assoc]
  let : Finite D := actualNormalizedComponentSpecialDivisor_finite q e s j hMark hNodal hDim
  let : IsProper (r q e j) := (actualNormalizedComponentPrestableFieldFibre q e j hNodal).proper
  let : LocallyOfFiniteType (i ≫ r q e j) := inferInstance
  have hf (x : D) : a (i x) = i x := by
    let t := finiteReducedScheme_rationalPoint (i ≫ r q e j) x
    let p := t ≫ i
    have hPoint : p ≫ ν ≫ q = 𝟙 _ := by
      rw [hν]
      change (t ≫ i) ≫ r q e j = 𝟙 _
      rw [Category.assoc]
      exact finiteReducedScheme_rationalPoint_ground (i ≫ r q e j) x
    have hMembership : p ∈ originalNormalizedSpecialPoints q e s j :=
      (originalNormalizedSpecialPoints_iff_factors_specialDivisor q e s j hMark p hPoint).mpr
        ⟨t, rfl⟩
    have h := congrArg (fun f : Spec (CommRingCat.of K) ⟶ N e j =>
      f (IsLocalRing.closedPoint K)) (hFix p hMembership)
    simpa only [p, t, Scheme.Hom.comp_apply, finiteReducedScheme_rationalPoint_apply] using h
  apply Set.Subset.antisymm
  · rintro _ ⟨x, rfl⟩
    exact ⟨x, (Scheme.Hom.comp_apply i a x).trans (hf x)⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨x, (hf x).symm.trans (Scheme.Hom.comp_apply i a x).symm⟩

set_option maxHeartbeats 1800000 in
-- The closed divisor comparison and relative canonical comparison use the very same scheme map.
/-- Preserving the original special divisor implies that the same actual
automorphism preserves the normalized curve's logarithmic line. -/
theorem actualNormalizedLogarithmicLineAutomorphism_exists
    (hMark : ∀ k, s k ≫ q = 𝟙 _) (hNodal : AtWorstNodal q)
    (hDim : topologicalKrullDim X ≤ 1) (a : N e j ≅ N e j)
    (ha : a.hom ≫ r q e j = r q e j)
    (h : Set.range (δ q e s j hMark) = Set.range (δ q e s j hMark ≫ a.hom)) :
    Nonempty ((Scheme.Modules.pullback a.hom).obj (logLine q e s j hMark hNodal) ≅
      logLine q e s j hMark hNodal) := by
  classical
  let i := δ q e s j hMark
  let : (N e j).IsSeparated := separated q e j hNodal
  let C := actualNormalizedComponentCanonicalModuleFrame q e j hNodal
  let M := actualCanonicalModuleAtlasLine C
  let I := ideal i
  let : IsReduced (actualNormalizedComponentSpecialDivisor q e s j hMark) :=
    actualNormalizedComponentSpecialDivisor_isReduced q e s j hMark
  obtain ⟨b, hb⟩ := actualReducedClosedSubschemeIsoTransport_exists i a h
  have hc : i.ker = i.ker.comap a.hom := calc
    i.ker = (hb.flip.isoPullback.hom ≫ pullback.fst a.hom i).ker :=
      congrArg Scheme.Hom.ker hb.flip.isoPullback_hom_fst.symm
    _ = (pullback.fst a.hom i).ker :=
      Scheme.Hom.ker_comp_of_isIso hb.flip.isoPullback.hom _
    _ = i.ker.comap a.hom := ker_fst_of_isClosedImmersion i a.hom
  let β := WP.Geometry.SectionConormal.Comparison.beta i i a.hom b.hom hb.w.symm
  have hCartier := actualNormalizedComponentSpecialDivisor_effectiveCartier q e s j
    hMark hNodal hDim
  let : IsIso β := cartierBeta_isIso_of_regular_local_equations i i a.hom b.hom hb.w.symm
    hc hCartier hCartier
  choose V hV frames using actualNormalizedComponentSpecialDivisorIdeal_rankOneFrames q e s j
    hMark hNodal hDim
  let U (x : N e j) := (V x).val
  have hU : iSup U = ⊤ :=
    eq_top_iff.mpr fun x _ => Opens.mem_iSup.mpr ⟨x, hV x⟩
  let γ := comparison a.hom I M
  let : IsIso γ := comparison_isIso_of_unit_frames (N e j) I M a.hom U hU
    (fun x => (frames x).some)
  let τ := actualCanonicalModuleAtlasLine_familyIso a ha C C
  exact ⟨asIso γ ≪≫ homIso (N e j) (asIso β) τ⟩

/-- The logarithmic line comparison for an actual automorphism fixing every
original normalized marked point and every original nodal branch. -/
theorem actualNormalizedLogarithmicLineAutomorphism_of_fixingPoints
    (hMark : ∀ k, s k ≫ q = 𝟙 _) (hNodal : AtWorstNodal q)
    (hDim : topologicalKrullDim X ≤ 1) (a : N e j ≅ N e j)
    (ha : a.hom ≫ r q e j = r q e j)
    (hFix : ∀ p ∈ originalNormalizedSpecialPoints q e s j, p ≫ a.hom = p) :
    Nonempty ((Scheme.Modules.pullback a.hom).obj (logLine q e s j hMark hNodal) ≅
      logLine q e s j hMark hNodal) :=
  actualNormalizedLogarithmicLineAutomorphism_exists q e s j hMark hNodal hDim a ha
    (actualNormalizedSpecialDivisor_range_eq_of_fixingPoints q e s j hMark hNodal hDim a.hom hFix)

set_option maxHeartbeats 1700000 in
-- Take the finite subcover after framing the actual Cartier ideal and canonical module.
/-- A finite set of nonempty original affine opens frames the actual
normalized logarithmic line. -/
theorem exists_actualNormalizedLogarithmicLine_finiteAffineFrames
    (hMark : ∀ k, s k ≫ q = 𝟙 _) (hNodal : AtWorstNodal q)
    (hDim : topologicalKrullDim X ≤ 1) :
    ∃ k : ℕ, ∃ U : Fin k → (N e j).affineOpens,
      (⨆ l, (U l).val) = ⊤ ∧ (∀ l, Nonempty (U l).val) ∧
      Nonempty (∀ l, (logLine q e s j hMark hNodal).over (U l).val ≅
        SheafOfModules.unit ((N e j).ringCatSheaf.over (U l).val)) := by
  classical
  let : (N e j).IsSeparated := separated q e j hNodal
  let C := actualNormalizedComponentCanonicalModuleFrame q e j hNodal
  let I := ideal (δ q e s j hMark)
  let M := actualCanonicalModuleAtlasLine C
  let L := logLine q e s j hMark hNodal
  choose V hV frames using actualNormalizedComponentSpecialDivisorIdeal_rankOneFrames q e s j
    hMark hNodal hDim
  let O (x : N e j) := (V x).val
  have hO : iSup O = ⊤ := eq_top_iff.mpr fun x _ => Opens.mem_iSup.mpr ⟨x, hV x⟩
  let U (x : N e j) : (N e j).affineOpens :=
    ⟨O x ⊓ (C x).originalOpen, (V x).property.inf (C x).originalOpen_isAffine⟩
  have hU (x : N e j) : x ∈ (U x).val := ⟨hV x, (C x).originalOpen_mem⟩
  have hFrame (x : N e j) : Nonempty
      (L.over (U x).val ≅ SheafOfModules.unit ((N e j).ringCatSheaf.over (U x).val)) := by
    let W := (U x).val
    let a := actualOpenFrame_restrict (show W ≤ O x from inf_le_left) (frames x).some
    let b := actualOpenFrame_restrict (show W ≤ (C x).originalOpen from inf_le_right)
      (actualOpenFrame_ofScheme (actualCanonicalModuleAtlasLine_frame C x))
    let φ := comparison W.ι I M
    let : IsIso φ := comparison_isIso_of_unit_frames (N e j) I M W.ι O hO
      (fun x => (frames x).some)
    exact ⟨actualOpenFrame_ofScheme ((Scheme.Modules.restrictFunctorIsoPullback W.ι).app L ≪≫
      asIso φ ≪≫ homIso W.toScheme (actualOpenFrame_pullbackIso a)
        (actualOpenFrame_pullbackIso b) ≪≫
      homUnitIso W.toScheme (unit W.toScheme))⟩
  let : IsProper (r q e j) := (actualNormalizedComponentPrestableFieldFibre q e j hNodal).proper
  let : CompactSpace ↥(N e j) := QuasiCompact.compactSpace_of_compactSpace (r q e j)
  have cover : (Set.univ : Set (N e j)) ⊆ ⋃ x : N e j, ((U x).val : Set (N e j)) :=
    fun x _ => Set.mem_iUnion.mpr ⟨x, hU x⟩
  obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subcover
    (fun x : N e j => ((U x).val : Set (N e j))) (fun x => (U x).val.isOpen) cover
  let b := (Fintype.equivFin ↥T).symm
  refine ⟨Fintype.card ↥T, fun j => U (b j).val, ?_, ?_, ?_⟩
  · apply eq_top_iff.mpr
    intro x hx
    obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (hT hx)
    exact Opens.mem_iSup.mpr ⟨b.symm ⟨y, hy⟩, by simpa using hxy⟩
  · intro j
    exact ⟨⟨(b j).val, hU (b j).val⟩⟩
  · exact ⟨fun j => (hFrame (b j).val).some⟩

end WP.AlgebraicGeometry.MarkedCurves
