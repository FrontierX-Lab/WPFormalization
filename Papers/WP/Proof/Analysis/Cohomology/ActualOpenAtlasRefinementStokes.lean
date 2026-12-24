import Papers.WP.Proof.Analysis.Cohomology.ActualOpenAtlasCutoffOverlap
import Papers.WP.Proof.Analysis.Cohomology.ActualOpenAtlasPartitionIntegrability

/-! An oriented open refinement with compatible scalar partitions gives
Stokes for the original finite quotient-chart integral. -/

noncomputable section
set_option autoImplicit false

open Filter ContinuousAlternatingMap
open scoped BigOperators ContDiff Topology

namespace WP.Geometry.Cohomology

private theorem overlapSheet_nonempty {G K : Type} [Fintype G] [Fintype K] [Nonempty G]
    {d : ℕ} {W U : Set (RealChartPoint d)} (L : FiniteQuotientOverlapLift G K W U) :
    Nonempty L.Sheet := by
  let _ := L.sheetFintype
  apply Fintype.card_pos_iff.mp
  exact Nat.pos_of_ne_zero fun h => Fintype.card_ne_zero (α := G)
    (L.order.trans (by rw [h, zero_mul]))

namespace OpenAtlasIntegralCutoff

variable {ι A : Type} [Fintype ι] {n : ℕ}
  {C : OpenSmoothChartArrows ι A (RealChartPoint (n + 1))}

/-- For the original quotient-chart integral, Stokes follows from the open
refinement, its actual arrow identifications, and the scalar partition.
Compatibility and support of the weighted derivative forms are derived. -/
theorem topIntegral_differential_of_oriented_refinement (P : OpenAtlasIntegralCutoff C)
    (G : ι → Type) (K : ι → ι → Type)
    [∀ i, Fintype (G i)] [∀ i, Nonempty (G i)]
    [∀ i j, Fintype (K i j)] [∀ i j, Nonempty (K i j)]
    (W : ι → ι → Set (RealChartPoint (n + 1))) (hW : ∀ i j, IsOpen (W i j))
    (L : ∀ i j, FiniteQuotientOverlapLift (G i) (K i j) (W i j) (C.chart i))
    (R : ∀ i j, FiniteQuotientOverlapLift (G j) (K i j) (W i j) (C.chart j))
    (ρ : ι → ι → RealChartPoint (n + 1) → ℝ)
    (hOne : ∀ i x, x ∈ C.chart i → ∑ j, ρ i j x = 1)
    (hSmooth : ∀ i j, ContDiffOn ℝ ∞ (ρ i j) (C.chart i))
    (hArrow : ∀ i j (s : (L i j).Sheet) (t : (R i j).Sheet), ∃ a : A,
      C.source a = i ∧ C.target a = j ∧
      (∀ x ∈ W i j, (L i j).map s x ∈ C.overlap a) ∧
      (∀ x ∈ W i j, C.arrow a ((L i j).map s x) = (R i j).map t x) ∧
      (∀ y ∈ C.overlap a, P.weight i y = ρ j i (C.arrow a y)) ∧
      (∀ y ∈ C.overlap a, ρ i j y = P.weight j (C.arrow a y)))
    (hLeftSupport : ∀ i j x, x ∈ C.chart i \ (⋃ s, (L i j).map s '' W i j) → ρ i j x = 0)
    (hRightSupport : ∀ i j x, x ∈ C.chart j \ (⋃ t, (R i j).map t '' W i j) →
      ρ j i =ᶠ[𝓝 x] 0)
    (α : C.forms n) : P.topIntegral G (C.differential n α) = 0 := by
  let leftPiece := fun i j => realChartWeight (ρ i j)
    (realExteriorCutoffDerivative (P.weight i) (α.val i))
  let rightPiece := fun i j => realChartWeight (P.weight j)
    (realExteriorCutoffDerivative (ρ j i) (α.val j))
  have hSheet (i j : ι) (s : (L i j).Sheet) (t : (R i j).Sheet) {x} (hx : x ∈ W i j) :
      (leftPiece i j ((L i j).map s x)).compContinuousLinearMap ((L i j).differential s x) =
        (rightPiece i j ((R i j).map t x)).compContinuousLinearMap ((R i j).differential t x) := by
    obtain ⟨a, hs, ht, hOverlap, hMap, hWeight, hValue⟩ := hArrow i j s t
    exact overlapLift_cutoffDerivative_agree (hW i j) a hs ht (L i j) (R i j) s t
      hOverlap hMap α hWeight hValue (fun y hy => by
        have hLocal := (hSmooth j i).contDiffAt ((C.chartOpen j).mem_nhds hy)
        exact hLocal.differentiableAt (by simp)) hx
  let rightSheet := fun i j => Classical.choice (overlapSheet_nonempty (R i j))
  let commonPiece := fun i j x =>
    (rightPiece i j ((R i j).map (rightSheet i j) x)).compContinuousLinearMap
      ((R i j).differential (rightSheet i j) x)
  apply P.topIntegral_differential_of_smooth_partition_lifts G K W
    (fun i j => (hW i j).measurableSet) L R ρ hOne hSmooth α commonPiece
  · intro i j s x hx
    exact hSheet i j s (rightSheet i j) hx
  · intro i j t x hx
    let s := Classical.choice (overlapSheet_nonempty (L i j))
    exact (hSheet i j s t hx).symm.trans (hSheet i j s (rightSheet i j) hx)
  · intro i j x hx
    simp [realChartWeight, hLeftSupport i j x hx]
  · intro i j x hx
    have hFDeriv : fderiv ℝ (ρ j i) x = 0 :=
      ((hRightSupport i j x hx).fderiv_eq (𝕜 := ℝ)).trans
        (fderiv_const_apply (𝕜 := ℝ) (x := x) (0 : ℝ))
    have hCovector : realExteriorCutoffDerivative (ρ j i) (α.val j) x = 0 := by
      simp only [realExteriorCutoffDerivative, hFDeriv, ContinuousLinearMap.zero_smulRight,
        ← alternatizeUncurryFinCLM_apply, _root_.map_zero]
    simp [realChartWeight, hCovector]

end OpenAtlasIntegralCutoff

end WP.Geometry.Cohomology
