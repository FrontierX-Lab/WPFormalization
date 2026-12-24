import Papers.WP.Proof.AlgebraicGeometry.ActualDenseChartGraphClosure
import Papers.WP.Proof.AlgebraicGeometry.ActualSchematicImageDominance
import Papers.WP.Proof.AlgebraicGeometry.ActualScalarGluedAtlas
import Mathlib.AlgebraicGeometry.Morphisms.Immersion

/-! On a chart whose ambient projection is one of the chosen chart
embeddings, the projection of the actual graph closure is an immersion. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves

variable {X P S B Q : Scheme.{0}} (g : X ⟶ S) (p : P ⟶ S)
  (U : X.Opens) (a : U.toScheme ⟶ P) (ha : U.ι ≫ g = a ≫ p)
  (j : B ⟶ X) [IsOpenImmersion j]

private abbrev graph := pullback.lift U.ι a ha
private abbrev cl := actualDenseChartGraphClosure g p U a ha
private abbrev pr := actualDenseChartGraphClosure_projection g p U a ha
private abbrev amb := actualDenseChartGraphClosure_ambient g p U a ha

private abbrev localProduct := pullback p (j ≫ g)
private abbrev localFirst := pullback.fst p (j ≫ g)
private abbrev localSecond := pullback.snd p (j ≫ g)

private def localToProduct : localProduct g p j ⟶ pullback g p :=
  actualScalarChartMap p g (j ≫ g) j rfl ≫ (pullbackSymmetry p g).hom

omit [IsOpenImmersion j] in
private theorem localToProduct_isPullback :
    IsPullback (localToProduct g p j) (localSecond g p j) (pullback.fst g p) j := by
  let w := actualScalarChartMap_isPullback p g (j ≫ g) j rfl
  exact w.of_iso (Iso.refl _) (pullbackSymmetry p g) (Iso.refl _) (Iso.refl _)
    (by simp [localToProduct]) (by simp) (by simp) (by simp)

private instance : IsOpenImmersion (localToProduct g p j) :=
  MorphismProperty.of_isPullback (localToProduct_isPullback g p j).flip inferInstance

private abbrev localGraph (ha : U.ι ≫ g = a ≫ p) :=
  pullback (graph g p U a ha).imageι (localToProduct g p j)

private abbrev localGraphToClosure (ha : U.ι ≫ g = a ≫ p) :=
  pullback.fst (graph g p U a ha).imageι (localToProduct g p j)

private abbrev localGraphToProduct (ha : U.ι ≫ g = a ≫ p) :=
  pullback.snd (graph g p U a ha).imageι (localToProduct g p j)

omit [IsOpenImmersion j] in
private theorem localGraph_isPullback :
    IsPullback (localGraphToClosure g p U a j ha)
      (localGraphToProduct g p U a j ha ≫ localSecond g p j) (pr g p U a ha) j := by
  exact (IsPullback.of_hasPullback (graph g p U a ha).imageι (localToProduct g p j)).paste_vert
    (localToProduct_isPullback g p j)

set_option maxHeartbeats 1200000 in
-- This argument compares three actual pullbacks with different chart projections.
/-- The actual projection of the graph closure into the ambient product
is an immersion after restriction over each chart used to construct it. -/
theorem actualDenseChartGraphClosure_ambient_isImmersion_on_chart
    [QuasiCompact (graph g p U a ha)]
    (e : U.toScheme ⟶ B) (he : e ≫ j = U.ι)
    (β : B ⟶ Q) [IsOpenImmersion β] (r : P ⟶ Q) (s : Q ⟶ S) [IsSeparated s]
    (hb : β ≫ s = j ≫ g) (hr : r ≫ s = p) (h : a ≫ r = e ≫ β) :
    IsImmersion (pullback.snd j (pr g p U a ha) ≫ amb g p U a ha) := by
  let y := localGraphToClosure g p U a j ha
  let z := localGraphToProduct g p U a j ha
  let v := localToProduct g p j
  let γ : U.toScheme ⟶ localProduct g p j :=
    pullback.lift a e (by rw [← Category.assoc, he, ha])
  have hγ : γ ≫ v = graph g p U a ha := by
    apply pullback.hom_ext
    · simp only [γ, v, localToProduct, Category.assoc, pullbackSymmetry_hom_comp_fst,
        actualScalarChartMap_snd, pullback.lift_snd_assoc, pullback.lift_fst]
      exact he
    · simp [γ, v, localToProduct]
  let d : U.toScheme ⟶ localGraph g p U a j ha :=
    pullback.lift (graph g p U a ha).toImage γ (by rw [Scheme.Hom.toImage_imageι, hγ])
  have hd₁ : d ≫ y = (graph g p U a ha).toImage := pullback.lift_fst _ _ _
  have hd₂ : d ≫ z = γ := pullback.lift_snd _ _ _
  have hdB : d ≫ z ≫ localSecond g p j = e := by
    rw [← Category.assoc, hd₂]
    exact pullback.lift_snd _ _ _
  have hRange : Set.range U.ι ⊆ Set.range j := by
    rw [← he]
    rintro _ ⟨x, rfl⟩
    exact ⟨e x, rfl⟩
  have hExterior : IsPullback e (𝟙 (U.toScheme)) j
      ((graph g p U a ha).toImage ≫ pr g p U a ha) := by
    change IsPullback e (𝟙 (U.toScheme)) j
      (actualDenseChartGraphClosure_chart g p U a ha ≫ pr g p U a ha)
    rw [actualDenseChartGraphClosure_chart_projection]
    rw [IsOpenImmersion.lift_uniq j U.ι hRange e he]
    exact IsOpenImmersion.isPullback_lift_id U.ι j hRange
  have hInner : IsPullback d (𝟙 (U.toScheme)) y (graph g p U a ha).toImage :=
    IsPullback.of_right (hdB.symm ▸ hExterior)
      (hd₁.trans (Category.id_comp _).symm) (localGraph_isPullback g p U a ha j).flip
  have _ : IsSchemeTheoreticallyDominant (graph g p U a ha).toImage :=
    actualImage_toImage_schemeTheoreticallyDominant _
  have _ : IsSchemeTheoreticallyDominant d :=
    IsSchemeTheoreticallyDominant.of_isPullback hInner.flip
  let l := localSecond g p j
  let m := localFirst g p j
  have hGround : (z ≫ l ≫ β) ≫ s = (z ≫ m ≫ r) ≫ s := by
    rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc, hb, hr]
    exact congrArg (z ≫ ·) (pullback.condition (f := p) (g := j ≫ g)).symm
  have hEq : z ≫ l ≫ β = z ≫ m ≫ r := by
    apply actual_eq_of_schemeTheoreticallyDominant_over_isSeparated d s _ _ hGround
    rw [reassoc_of% hd₂, reassoc_of% hd₂]
    change γ ≫ pullback.snd p (j ≫ g) ≫ β = γ ≫ pullback.fst p (j ≫ g) ≫ r
    rw [pullback.lift_snd_assoc, pullback.lift_fst_assoc, h]
  let i : localGraph g p U a j ha ⟶ pullback β r :=
    pullback.lift (z ≫ l) (z ≫ m) (by simpa only [Category.assoc] using hEq)
  let k : pullback β r ⟶ localProduct g p j :=
    pullback.lift (pullback.snd β r) (pullback.fst β r) (by
      rw [← hr, ← hb, ← Category.assoc, ← Category.assoc, pullback.condition])
  have hComp : i ≫ k = z := by apply pullback.hom_ext <;> simp [i, k, l, m]
  have _ : Mono k := by
    constructor
    intro T f₁ f₂ hF
    apply pullback.hom_ext
    · have H := congrArg (· ≫ localSecond g p j) hF
      simpa [k] using H
    · have H := congrArg (· ≫ localFirst g p j) hF
      simpa [k] using H
  have _ : IsClosedImmersion (i ≫ k) := by
    rw [hComp]
    exact inferInstanceAs (IsClosedImmersion
      (pullback.snd (graph g p U a ha).imageι (localToProduct g p j)))
  have _ : IsClosedImmersion i := IsClosedImmersion.of_comp _ k
  have hLoc : IsImmersion (z ≫ m) := by
    rw [← show i ≫ pullback.snd β r = z ≫ m from pullback.lift_snd _ _ _]
    infer_instance
  let L := (localGraph_isPullback g p U a ha j).flip
  have hProj : y ≫ amb g p U a ha = z ≫ m := by
    change y ≫ (graph g p U a ha).imageι ≫ pullback.snd g p = z ≫ m
    rw [← Category.assoc, pullback.condition, Category.assoc]
    exact congrArg (z ≫ ·) (show localToProduct g p j ≫ pullback.snd g p = m by
      simp [localToProduct, m])
  rw [← L.isoPullback_inv_snd, Category.assoc, hProj]
  infer_instance

end WP.AlgebraicGeometry.MarkedCurves
