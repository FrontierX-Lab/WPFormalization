import Papers.WP.Proof.AlgebraicGeometry.ActualDenseChartGraphBirational
import Papers.WP.Proof.AlgebraicGeometry.ActualProjectiveLineProductChartDimension

/-! The actual graph closure of a chart morphism into the original
projective line has one-dimensional source over its original field. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.ProjectiveNodeComponents WP.Geometry.NonzeroProjectiveLine
open WP.AlgebraicGeometry.CurveGenus
open scoped WP.Geometry.NonzeroProjectiveLine

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] {X : Scheme.{0}} [IsIntegral X]
  (q : X ⟶ Spec (CommRingCat.of K))
  (U : X.Opens) [Nonempty U] (a : U.toScheme ⟶ projectiveLine K)
  (ha : U.ι ≫ q = a ≫ lineStructureMorphism K)
  [QuasiCompact (pullback.lift U.ι a ha)]

private abbrev p := lineStructureMorphism K
private abbrev j := pullback.lift U.ι a ha
private abbrev C := actualProjectiveLineProductCover q
private abbrev L := actualOriginalSpecChartCover X

private theorem polynomialSpec_nontrivial (K : Type) [Field K] :
    Nontrivial ↥(Spec (CommRingCat.of (Polynomial K))) := by
  cases subsingleton_or_nontrivial ↥(Spec (CommRingCat.of (Polynomial K))) with
  | inr h => exact h
  | inl h =>
    let := h
    have hZ := topologicalKrullDim_zero_of_discreteTopology ↥(Spec (CommRingCat.of (Polynomial K)))
    rw [polynomialScheme_dimension K] at hZ
    norm_num at hZ

set_option maxHeartbeats 1300000 in
-- Compare the original product chart projections with both actual pullback projections.
private theorem actualDenseProjectiveGraph_productChart_not_subset (i : (C q).I₀) :
    ¬ Set.range ((C q).f i) ⊆ Set.range (j q U a ha).imageι := by
  change X × Bool at i
  let f := (L (X := X)).f i.1
  let g := linePolynomialChart K i.2
  let J := (C q).f i
  let s := pullback.fst (f ≫ q) (g ≫ p (K := K))
  let t := pullback.snd (f ≫ q) (g ≫ p (K := K))
  have hF : J ≫ pullback.fst q (p (K := K)) = s ≫ f := by
    dsimp [J, C, actualProjectiveLineProductCover, f, g, s, lineTwoChartCover, L]
    simp; rfl
  have hG : J ≫ pullback.snd q (p (K := K)) = t ≫ g := by
    dsimp [J, C, actualProjectiveLineProductCover, f, g, t, lineTwoChartCover, L]
    simp; rfl
  have hW : (f.opensRange : Set X).Nonempty :=
    ⟨i.1, actualOriginalSpecChartCover_mem i.1⟩
  have hx : genericPoint ↥X ∈ f.opensRange :=
    ((genericPoint_spec ↥X).mem_open_set_iff f.opensRange.isOpen).mpr (by simpa using hW)
  have hxU : genericPoint ↥X ∈ U :=
    ((genericPoint_spec ↥X).mem_open_set_iff U.isOpen).mpr (by simpa using ‹Nonempty U›)
  obtain ⟨u, hu⟩ := hx
  let : Nontrivial ↥(Spec (CommRingCat.of (Polynomial K))) := polynomialSpec_nontrivial K
  obtain ⟨v₀, v₁, hv⟩ := exists_pair_ne ↥(Spec (CommRingCat.of (Polynomial K)))
  obtain ⟨z₀, hz₀₁, hz₀₂⟩ := Scheme.Pullback.exists_preimage_pullback (f := f ≫ q)
    (g := g ≫ p (K := K)) u v₀ (Subsingleton.elim _ _)
  obtain ⟨z₁, hz₁₁, hz₁₂⟩ := Scheme.Pullback.exists_preimage_pullback (f := f ≫ q)
    (g := g ≫ p (K := K)) u v₁ (Subsingleton.elim _ _)
  have hFirst (z : ↥(pullback (f ≫ q) (g ≫ p (K := K)))) (hz : s z = u) :
      pullback.fst q (p (K := K)) (J z) = genericPoint ↥X := by
    rw [← Scheme.Hom.comp_apply, hF, Scheme.Hom.comp_apply]
    exact (congrArg f hz).trans hu
  have hSecond (z : ↥(pullback (f ≫ q) (g ≫ p (K := K))))
      (v : ↥(Spec (CommRingCat.of (Polynomial K)))) (hz : t z = v) :
      pullback.snd q (p (K := K)) (J z) = g v := by
    rw [← Scheme.Hom.comp_apply, hG, Scheme.Hom.comp_apply]
    exact congrArg g hz
  let : IsProper (p (K := K)) := WP.Geometry.ProjectiveLineRigidity.lineStructure_proper K
  intro hSub
  obtain ⟨w₀, hw₀⟩ := actualDenseChartGraphClosure_overChart_mem_originalGraph q (p (K := K)) U a ha
    (hSub ⟨z₀, rfl⟩) (by rw [hFirst z₀ hz₀₁]; exact hxU)
  obtain ⟨w₁, hw₁⟩ := actualDenseChartGraphClosure_overChart_mem_originalGraph q (p (K := K)) U a ha
    (hSub ⟨z₁, rfl⟩) (by rw [hFirst z₁ hz₁₁]; exact hxU)
  have h₀ : U.ι w₀ = genericPoint ↥X := by
    rw [← pullback.lift_fst U.ι a ha, Scheme.Hom.comp_apply, hw₀]
    exact hFirst z₀ hz₀₁
  have h₁ : U.ι w₁ = genericPoint ↥X := by
    rw [← pullback.lift_fst U.ι a ha, Scheme.Hom.comp_apply, hw₁]
    exact hFirst z₁ hz₁₁
  have he : w₀ = w₁ := U.ι.isOpenEmbedding.injective (h₀.trans h₁.symm)
  apply hv (g.isOpenEmbedding.injective ?_)
  rw [← hSecond z₀ v₀ hz₀₂, ← hSecond z₁ v₁ hz₁₂, ← hw₀, ← hw₁, he]

set_option maxHeartbeats 1300000 in
-- Restrict the original graph to the literal affine polynomial product charts.
/-- The graph closure inside the actual product of an integral curve and
its original projective line has dimension at most one. -/
theorem actualDenseProjectiveGraph_dimensionLeOne [LocallyOfFiniteType q]
    (hX : topologicalKrullDim X ≤ 1) :
    topologicalKrullDim (actualDenseChartGraphClosure q (p (K := K)) U a ha) ≤ 1 := by
  let B : (actualDenseChartGraphClosure q (p (K := K)) U a ha).OpenCover :=
    (C q).pullback₁ (j q U a ha).imageι
  have hB (z : actualDenseChartGraphClosure q (p (K := K)) U a ha) :
      ∃ i : B.I₀, ∃ y : B.X i, B.f i y = z := by
    obtain ⟨y, hy⟩ := Scheme.Cover.covers B z
    exact ⟨Scheme.Cover.idx B z, y, hy⟩
  apply dimension_le_of_open_cover (fun i => B.f i) (fun i => (B.f i).isOpenEmbedding) hB 1
  intro i
  change X × Bool at i
  let f := (L (X := X)).f i.1
  let D := (C q).X i
  let Z := B.X i
  let r : Z ⟶ D := pullback.snd (j q U a ha).imageι ((C q).f i)
  let : IsClosedImmersion r := inferInstanceAs (IsClosedImmersion (pullback.snd _ _))
  have hx : i.1 ∈ ((L (X := X)).f i.1).opensRange := actualOriginalSpecChartCover_mem i.1
  obtain ⟨x, _⟩ := hx
  let : Nonempty ↥((L (X := X)).X i.1) := ⟨x⟩
  let : Nonempty ↥(Spec Γ(X, (X.affineCover.f (X.affineCover.idx i.1)).opensRange)) := ⟨x⟩
  obtain ⟨hInt, hDim⟩ := actualProjectiveLineProductChart_integral_dimension q hX _ f i.2
  let : IsIntegral D := hInt
  apply actualClosedProperSubscheme_dimensionLeOne r hDim
  intro hEq
  apply actualDenseProjectiveGraph_productChart_not_subset q U a ha i
  rintro _ ⟨d, rfl⟩
  obtain ⟨v, hv⟩ : d ∈ Set.range r := hEq.symm ▸ Set.mem_univ d
  refine ⟨pullback.fst (j q U a ha).imageι ((C q).f i) v, ?_⟩
  rw [← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply]
  exact congrArg ((C q).f i) hv

end WP.AlgebraicGeometry.MarkedCurves
