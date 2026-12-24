import Papers.WP.Proof.Analysis.Cohomology.ActualOpenAtlasChernPullback
import Papers.WP.Proof.AlgebraicGeometry.ActualOrbifoldChernPairing

/-! Integral invariance under an oriented chart permutation. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
namespace WP.Geometry.Cohomology.OpenSmoothChartMap

variable {I A : Type} [Fintype I] {d : ℕ}
    {C : OpenSmoothChartArrows I A (RealChartPoint d)}
    (F : OpenSmoothChartMap C C) (P : OpenAtlasIntegralCutoff C)
    (G : I → Type) [∀ i, Fintype (G i)]

/-- The local changes have degree one and preserve the actual quotient weights. -/
structure OrientedChartPermutation : Prop where
  indices : Function.Bijective F.onIndex
  charts : ∀ i, BijOn (F.onChart i) (C.chart i) (C.chart (F.onIndex i))
  oriented : ∀ i x, x ∈ C.chart i → 0 ≤ (fderiv ℝ (F.onChart i) x).det
  cutoff : ∀ i x, x ∈ C.chart i → P.weight (F.onIndex i) (F.onChart i x) = P.weight i x
  orders : ∀ i, Fintype.card (G (F.onIndex i)) = Fintype.card (G i)

theorem topIntegral_relabel (h : F.OrientedChartPermutation P G) (z : C.forms d) :
    P.topIntegral G (F.pullbackForm z) = P.topIntegral G z := by
  let e := Equiv.ofBijective _ h.indices
  let f := fun i => finiteQuotientTopIntegral (G i) (C.chart i)
    (realChartWeight (P.weight i) (z.val i))
  change (∑ i, finiteQuotientTopIntegral (G i) (C.chart i)
    (realChartWeight (P.weight i) ((F.pullbackForm z).val i))) = ∑ i, f i
  rw [← e.sum_comp f]
  refine Finset.sum_congr rfl fun i _ => ?_
  change _ = f (F.onIndex i)
  dsimp only [f, finiteQuotientTopIntegral]
  rw [h.orders i, ← (h.charts i).image_eq]
  have hd (x) (hx : x ∈ C.chart i) :
      HasFDerivWithinAt (F.onChart i) (fderiv ℝ (F.onChart i) x) (C.chart i) x :=
    (((F.smooth i).contDiffAt ((C.chartOpen i).mem_nhds hx)).differentiableAt
      (by simp)).hasFDerivAt.hasFDerivWithinAt
  rw [← realChartTopIntegral_pullback (C.chart i) (C.chartOpen i).measurableSet
    (F.onChart i) _ (h.charts i).injOn hd (h.oriented i)]
  congr 1
  apply setIntegral_congr_fun (C.chartOpen i).measurableSet
  intro x hx
  dsimp only [realChartWeight]
  rw [h.cutoff i x hx, F.pullbackForm_apply z i hx]
  rfl

end WP.Geometry.Cohomology.OpenSmoothChartMap
