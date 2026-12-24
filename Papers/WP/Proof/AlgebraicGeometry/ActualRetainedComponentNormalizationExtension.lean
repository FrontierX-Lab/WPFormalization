import Papers.WP.Proof.AlgebraicGeometry.ActualNodalClosedComponentNormalization
import Papers.WP.Proof.AlgebraicGeometry.ActualProperIntegralValuationDenseOpenIso
import Papers.WP.Proof.AlgebraicGeometry.ActualReducedCurveComponentNormalizationCoproduct

/-! The isomorphism of the actual dense normalized charts of a retained
component extends over each original proper normalized curve. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.Prestable Scheme.IdealSheafData

namespace WP.AlgebraicGeometry.MarkedCurves

private abbrev N {X : Scheme.{0}} (A : IrreducibleComponent X) :=
  actualIntegralSchemeNormalization (actualReducedCurveComponent A)

private abbrev v {X : Scheme.{0}} (A : IrreducibleComponent X) :=
  actualIntegralSchemeNormalizationMap (actualReducedCurveComponent A) ≫
    actualReducedCurveComponentι A

private theorem component_range {X : Scheme.{0}} (A : IrreducibleComponent X) :
    Set.range (actualReducedCurveComponentι A) = A.val := by
  rw [actualReducedCurveComponentι, range_subschemeι]
  rfl

set_option maxHeartbeats 3200000 in
-- Extend the actual chart isomorphism and compare the two maps by dominance.
/-- An actual shared dense open of a retained normalized component extends
to an isomorphism that commutes with the original contraction everywhere. -/
theorem exists_actualRetainedComponentNormalizationIso_of_denseOpenIso
    {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
    {X Y : Scheme.{0}} [IsReduced X] [IsReduced Y] [IsNoetherian X] [IsNoetherian Y]
    (p : X ⟶ Spec (CommRingCat.of K)) (q : Y ⟶ Spec (CommRingCat.of K)) [IsProper p] [IsProper q]
    (hP : AtWorstNodal p) (hQ : AtWorstNodal q) (c : X ⟶ Y) (hc : c ≫ q = p)
    (A : IrreducibleComponent X) (B : IrreducibleComponent Y)
    (U : (N A).Opens) (V : (N B).Opens) (hU : Dense (U : Set (N A))) (hV : Dense (V : Set (N B)))
    (e : U.toScheme ≅ V.toScheme) (he : e.hom ≫ V.ι ≫ v B = U.ι ≫ v A ≫ c) :
    ∃ E : N A ≅ N B, E.hom ≫ v B = v A ≫ c := by
  have hA : Set.range (actualReducedCurveComponentι A) ∈ irreducibleComponents X :=
    (component_range A).symm ▸ A.property
  have hB : Set.range (actualReducedCurveComponentι B) ∈ irreducibleComponents Y :=
    (component_range B).symm ▸ B.property
  obtain ⟨hNA, _, _, _, hPrA, hDimA, hIntA, _⟩ :=
    actualNodalClosedComponent_normalization p hP (actualReducedCurveComponentι A) hA
  obtain ⟨hNB, _, _, _, hPrB, hDimB, hIntB, _⟩ :=
    actualNodalClosedComponent_normalization q hQ (actualReducedCurveComponentι B) hB
  let : IsIntegral (N A) := hNA
  let : IsIntegral (N B) := hNB
  let r := v A ≫ p
  let t := v B ≫ q
  let : IsProper r := by
    dsimp only [r, v]
    rw [Category.assoc]
    exact hPrA
  let : IsProper t := by
    dsimp only [t, v]
    rw [Category.assoc]
    exact hPrB
  let : IsLocallyNoetherian (N A) := LocallyOfFiniteType.isLocallyNoetherian r
  let : CompactSpace (N A) := QuasiCompact.compactSpace_of_compactSpace r
  let : IsNoetherian (N A) := ⟨⟩
  let : IsLocallyNoetherian (N B) := LocallyOfFiniteType.isLocallyNoetherian t
  let : CompactSpace (N B) := QuasiCompact.compactSpace_of_compactSpace t
  let : IsNoetherian (N B) := ⟨⟩
  have he' : e.hom ≫ V.ι ≫ t = U.ι ≫ r := by
    calc
      e.hom ≫ V.ι ≫ t = (e.hom ≫ V.ι ≫ v B) ≫ q := by simp [t, Category.assoc]
      _ = (U.ι ≫ v A ≫ c) ≫ q := by rw [he]
      _ = U.ι ≫ r := by simp [r, Category.assoc, hc]
  obtain ⟨E, _, hE⟩ := exists_actualProperNormalCurveIso_of_denseOpenIso r t
    hDimA.le hDimB.le hIntA hIntB U V hU hV e he'
  let : Y.IsSeparated := ⟨by rw [← terminal.comp_from q]; infer_instance⟩
  let : IsDominant U.ι := ⟨by simpa only [DenseRange, Scheme.Opens.range_ι] using hU⟩
  refine ⟨E, ext_of_isDominant U.ι ?_⟩
  rw [← Category.assoc, hE, Category.assoc]
  exact he

set_option maxHeartbeats 3200000 in
-- Present the intersecting charts as dense opens of both normalized components.
/-- Two genuine open normalized charts with a shared image point extend to
the actual global over-contraction isomorphism of the retained components. -/
theorem exists_actualRetainedComponentNormalizationIso_of_overlappingCharts
    {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
    {X Y : Scheme.{0}} [IsReduced X] [IsReduced Y] [IsNoetherian X] [IsNoetherian Y]
    (p : X ⟶ Spec (CommRingCat.of K)) (q : Y ⟶ Spec (CommRingCat.of K)) [IsProper p] [IsProper q]
    (hP : AtWorstNodal p) (hQ : AtWorstNodal q) (c : X ⟶ Y) (hc : c ≫ q = p)
    (A : IrreducibleComponent X) (B : IrreducibleComponent Y)
    (U : (N A).Opens) (V : (N B).Opens)
    [IsOpenImmersion (U.ι ≫ v A ≫ c)] [IsOpenImmersion (V.ι ≫ v B)]
    (z : Y) (ha : z ∈ Set.range (U.ι ≫ v A ≫ c)) (hb : z ∈ Set.range (V.ι ≫ v B)) :
    ∃ E : N A ≅ N B, E.hom ≫ v B = v A ≫ c := by
  let _ : IsIntegral (N A) := (actualNodalClosedComponent_normalization p hP
    (actualReducedCurveComponentι A) ((component_range A).symm ▸ A.property)).1
  let _ : IsIntegral (N B) := (actualNodalClosedComponent_normalization q hQ
    (actualReducedCurveComponentι B) ((component_range B).symm ▸ B.property)).1
  let a := U.ι ≫ v A ≫ c
  let b := V.ι ≫ v B
  let Z := a.opensRange ⊓ b.opensRange
  let W₀ := a ⁻¹ᵁ Z
  let W₁ := b ⁻¹ᵁ Z
  have hh₀ : (W₀.ι ≫ a).opensRange = Z := by
    simp only [W₀, Scheme.Hom.opensRange_comp, Scheme.Opens.opensRange_ι,
      Scheme.Hom.image_preimage_eq_opensRange_inf]
    exact inf_eq_right.mpr inf_le_left
  have hh₁ : (W₁.ι ≫ b).opensRange = Z := by
    simp only [W₁, Scheme.Hom.opensRange_comp, Scheme.Opens.opensRange_ι,
      Scheme.Hom.image_preimage_eq_opensRange_inf]
    exact inf_eq_right.mpr inf_le_right
  have hR₀ : Set.range (W₀.ι ≫ a) = (Z : Set Y) := congrArg (fun W : Y.Opens => (W : Set Y)) hh₀
  have hR₁ : Set.range (W₁.ι ≫ b) = (Z : Set Y) := congrArg (fun W : Y.Opens => (W : Set Y)) hh₁
  let e := IsOpenImmersion.isoOfRangeEq (W₀.ι ≫ a) (W₁.ι ≫ b) (hR₀.trans hR₁.symm)
  let U' := U.ι ''ᵁ W₀
  let V' := V.ι ''ᵁ W₁
  let u := U.ι.isoImage W₀
  let v' := V.ι.isoImage W₁
  have hz : z ∈ Z := ⟨ha, hb⟩
  obtain ⟨x, _⟩ : z ∈ Set.range (W₀.ι ≫ a) := hR₀.symm ▸ hz
  obtain ⟨y, _⟩ : z ∈ Set.range (W₁.ι ≫ b) := hR₁.symm ▸ hz
  have hU : Dense (U' : Set (N A)) := U'.isOpen.dense ⟨(u.hom x).val, (u.hom x).property⟩
  have hV : Dense (V' : Set (N B)) := V'.isOpen.dense ⟨(v'.hom y).val, (v'.hom y).property⟩
  have he : e.hom ≫ W₁.ι ≫ b = W₀.ι ≫ a := IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
  have hCom : (u.symm ≪≫ e ≪≫ v').hom ≫ V'.ι ≫ v B = U'.ι ≫ v A ≫ c := by
    change (u.inv ≫ e.hom ≫ v'.hom) ≫ V'.ι ≫ v B = _
    rw [Category.assoc, Category.assoc, Scheme.Hom.isoImage_hom_ι_assoc]
    change u.inv ≫ e.hom ≫ W₁.ι ≫ b = _
    rw [he]
    exact Scheme.Hom.isoImage_inv_ι_assoc U.ι W₀ (v A ≫ c)
  exact exists_actualRetainedComponentNormalizationIso_of_denseOpenIso p q hP hQ c hc A B
    U' V' hU hV (u.symm ≪≫ e ≪≫ v') hCom

end WP.AlgebraicGeometry.MarkedCurves
