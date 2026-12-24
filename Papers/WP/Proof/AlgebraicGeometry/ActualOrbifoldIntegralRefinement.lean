import Papers.WP.Proof.Analysis.Cohomology.ActualOpenAtlasEvenIntegration
import Papers.WP.Proof.Analysis.Cohomology.ActualOpenAtlasQuotientChernClass
import Papers.WP.Proof.Analysis.Cohomology.ActualOpenAtlasRefinementStokes

/-! Independence of the weighted integral on a common oriented refinement. -/

noncomputable section
set_option autoImplicit false

open Filter Function MeasureTheory ContinuousAlternatingMap
open scoped BigOperators ContDiff Topology

namespace WP.Geometry.Cohomology.OpenAtlasIntegralCutoff

variable {ι A : Type} {d : ℕ} {C : OpenSmoothChartArrows ι A (RealChartPoint d)}

private theorem twiceWeighted_agree {G H K : Type} [Fintype G] [Fintype H] [Fintype K]
    {W : Set (RealChartPoint d)} (hW : IsOpen W) (a : A)
    {i j : ι} (hSource : C.source a = i) (hTarget : C.target a = j)
    (L : FiniteQuotientOverlapLift G K W (C.chart i))
    (R : FiniteQuotientOverlapLift H K W (C.chart j))
    (s : L.Sheet) (t : R.Sheet)
    (hOverlap : ∀ x ∈ W, L.map s x ∈ C.overlap a)
    (hMap : ∀ x ∈ W, C.arrow a (L.map s x) = R.map t x)
    (α : C.forms d) {χ ψ η ξ : RealChartPoint d → ℝ}
    (hWeight : ∀ y ∈ C.overlap a, χ y = ψ (C.arrow a y))
    (hValue : ∀ y ∈ C.overlap a, η y = ξ (C.arrow a y))
    {x : RealChartPoint d} (hx : x ∈ W) :
    (realChartWeight η (realChartWeight χ (α.val i))
      (L.map s x)).compContinuousLinearMap (L.differential s x) =
    (realChartWeight ψ (realChartWeight ξ (α.val j))
      (R.map t x)).compContinuousLinearMap (R.differential t x) := by
  subst i
  subst j
  have hy := hOverlap x hx
  have hSmooth := (C.smooth a).contDiffAt ((C.overlapOpen a).mem_nhds hy)
  have hArrow := hSmooth.differentiableAt (by simp)
  have hL := (L.hasDerivative s x hx).hasFDerivAt (hW.mem_nhds hx)
  have hR := (R.hasDerivative t x hx).hasFDerivAt (hW.mem_nhds hx)
  have hGerm : C.arrow a ∘ L.map s =ᶠ[𝓝 x] R.map t := by
    filter_upwards [hW.mem_nhds hx] with y hy'
    exact hMap y hy'
  have hDerivative := hGerm.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp x hArrow hL.differentiableAt, hL.fderiv, hR.fderiv] at hDerivative
  simp only [realChartWeight]
  rw [C.compatible α a hy, hWeight _ hy, hValue _ hy, hMap x hx, smul_comm]
  apply ContinuousAlternatingMap.ext
  intro v
  simp only [compContinuousLinearMap_apply, ContinuousAlternatingMap.smul_apply]
  exact congrArg (fun D : RealChartPoint d →L[ℝ] RealChartPoint d =>
    ψ (R.map t x) • ξ (R.map t x) • α.val (C.target a) (R.map t x) (D ∘ v)) hDerivative

private theorem twiceWeighted_integrable (P : OpenAtlasIntegralCutoff C) (α : C.forms d)
    (i : ι) {ρ : RealChartPoint d → ℝ} (hρ : ContDiffOn ℝ ∞ ρ (C.chart i)) :
    Integrable (fun x => realChartWeight ρ (realChartWeight (P.weight i) (α.val i)) x
      (Pi.basisFun ℝ (Fin d))) := by
  have he : realChartWeight ρ (realChartWeight (P.weight i) (α.val i)) =
      fun x => P.weight i x • ρ x • α.val i x := by
    funext x
    exact smul_comm _ _ _
  rw [he]
  exact integrable_chartCutoff_coefficient (C.chartOpen i) (P.smooth i) (P.compact i)
    (P.subordinate i) (hρ.smul (α.property.1 i)) (Pi.basisFun ℝ (Fin d))

private theorem sheet_inhabited {G K : Type} [Fintype G] [Fintype K] [Nonempty G]
    {W U : Set (RealChartPoint d)} (L : FiniteQuotientOverlapLift G K W U) :
    Nonempty L.Sheet := by
  let _ := L.sheetFintype
  apply Fintype.card_pos_iff.mp
  exact Nat.pos_of_ne_zero fun h => Fintype.card_ne_zero (α := G)
    (L.order.trans (by rw [h, zero_mul]))

/-- The two atlas integrals agree on every cohomology class if the cutoffs restrict
to smooth partitions on the same oriented quotient refinement. Only the scalar
restrictions and the actual chart maps need to be compared. -/
theorem cohomologyTopIntegral_eq_of_common_refinement [Fintype ι] {n : ℕ}
    {B : OpenSmoothChartArrows ι A (RealChartPoint (2 * n))}
    (P Q : OpenAtlasIntegralCutoff B) (G H : ι → Type) (K : ι → ι → Type)
    [∀ i, Fintype (G i)] [∀ j, Fintype (H j)] [∀ i j, Fintype (K i j)]
    [∀ i, Nonempty (G i)] [∀ j, Nonempty (H j)] [∀ i j, Nonempty (K i j)]
    (hP : B.exactForms (2 * n) ≤ LinearMap.ker ((P.topIntegral G).comp
      (B.closedForms (2 * n)).subtype))
    (hQ : B.exactForms (2 * n) ≤ LinearMap.ker ((Q.topIntegral H).comp
      (B.closedForms (2 * n)).subtype))
    (W : ι → ι → Set (RealChartPoint (2 * n))) (hW : ∀ i j, IsOpen (W i j))
    (L : ∀ i j, FiniteQuotientOverlapLift (G i) (K i j) (W i j) (B.chart i))
    (R : ∀ i j, FiniteQuotientOverlapLift (H j) (K i j) (W i j) (B.chart j))
    (ρ σ : ι → ι → RealChartPoint (2 * n) → ℝ)
    (hOne : ∀ i x, x ∈ B.chart i → ∑ j, ρ i j x = 1)
    (hOne' : ∀ j x, x ∈ B.chart j → ∑ i, σ j i x = 1)
    (hSmooth : ∀ i j, ContDiffOn ℝ ∞ (ρ i j) (B.chart i))
    (hSmooth' : ∀ j i, ContDiffOn ℝ ∞ (σ j i) (B.chart j))
    (hArrow : ∀ i j (s : (L i j).Sheet) (t : (R i j).Sheet), ∃ a : A,
      B.source a = i ∧ B.target a = j ∧
      (∀ x ∈ W i j, (L i j).map s x ∈ B.overlap a) ∧
      (∀ x ∈ W i j, B.arrow a ((L i j).map s x) = (R i j).map t x) ∧
      (∀ y ∈ B.overlap a, P.weight i y = σ j i (B.arrow a y)) ∧
      (∀ y ∈ B.overlap a, ρ i j y = Q.weight j (B.arrow a y)))
    (hLeft : ∀ i j x, x ∈ B.chart i \ (⋃ s, (L i j).map s '' W i j) → ρ i j x = 0)
    (hRight : ∀ i j x, x ∈ B.chart j \ (⋃ t, (R i j).map t '' W i j) → σ j i x = 0) :
    P.cohomologyTopIntegral G hP = Q.cohomologyTopIntegral H hQ := by
  apply LinearMap.ext
  intro z
  obtain ⟨w, rfl⟩ := (B.exactForms (2 * n)).mkQ_surjective z
  rw [cohomologyTopIntegral_mk, cohomologyTopIntegral_mk]
  let α := w.val
  let leftPiece := fun i j => realChartWeight (ρ i j) (realChartWeight (P.weight i) (α.val i))
  let rightPiece := fun i j => realChartWeight (σ j i) (realChartWeight (Q.weight j) (α.val j))
  have hSheet (i j : ι) (s : (L i j).Sheet) (t : (R i j).Sheet) {x} (hx : x ∈ W i j) :
      (leftPiece i j ((L i j).map s x)).compContinuousLinearMap ((L i j).differential s x) =
        (rightPiece i j ((R i j).map t x)).compContinuousLinearMap ((R i j).differential t x) := by
    obtain ⟨a, hs, ht, ho, hm, hp, hq⟩ := hArrow i j s t
    exact twiceWeighted_agree (hW i j) a hs ht (L i j) (R i j) s t ho hm α hp hq hx
  let t := fun i j => Classical.choice (sheet_inhabited (R i j))
  let θ := fun i j x =>
    (rightPiece i j ((R i j).map (t i j) x)).compContinuousLinearMap
      ((R i j).differential (t i j) x)
  refine finiteQuotientTopIntegral_partition_exchange G H K B.chart B.chart W
    (fun i => (B.chartOpen i).measurableSet) (fun j => (B.chartOpen j).measurableSet)
    (fun i j => (hW i j).measurableSet) L R α.val α.val P.weight Q.weight ρ σ hOne hOne' θ
    ?_ ?_ ?_ ?_ ?_ ?_
  · intro i j s x hx
    exact hSheet i j s (t i j) hx
  · intro i j u x hx
    let s := Classical.choice (sheet_inhabited (L i j))
    exact (hSheet i j s u hx).symm.trans (hSheet i j s (t i j) hx)
  · intro i j x hx
    simp [realChartWeight, hLeft i j x hx]
  · intro i j x hx
    simp [realChartWeight, hRight i j x hx]
  · exact fun i j => twiceWeighted_integrable P α i (hSmooth i j)
  · exact fun i j => twiceWeighted_integrable Q α j (hSmooth' j i)

end WP.Geometry.Cohomology.OpenAtlasIntegralCutoff
