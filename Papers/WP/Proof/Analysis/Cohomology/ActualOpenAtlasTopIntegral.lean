import Papers.WP.Proof.Analysis.Cohomology.ActualFiniteQuotientPartitionExchange
import Papers.WP.Proof.Analysis.Cohomology.ActualOpenAtlasDeRham
import Papers.WP.Proof.Analysis.Cohomology.ActualOpenChartCompactCutoff

/-! The top-degree integral of compatible real forms is the actual finite sum
of Lebesgue chart integrals weighted by the full stabilizer orders. -/

noncomputable section
set_option autoImplicit false

open Function MeasureTheory
open scoped BigOperators ContDiff

namespace WP.Geometry.Cohomology

variable {ι A : Type} {d : ℕ}

/-- Smooth compact cutoffs on the original open charts used in the quotient
top-degree integral. Partition compatibility is checked by overlap exchange. -/
structure OpenAtlasIntegralCutoff (C : OpenSmoothChartArrows ι A (RealChartPoint d)) where
  weight : ι → RealChartPoint d → ℝ
  smooth : ∀ i, ContDiff ℝ ∞ (weight i)
  compact : ∀ i, HasCompactSupport (weight i)
  subordinate : ∀ i, tsupport (weight i) ⊆ C.chart i

namespace OpenAtlasIntegralCutoff

variable [Fintype ι] {C : OpenSmoothChartArrows ι A (RealChartPoint d)}
  (P : OpenAtlasIntegralCutoff C) (G : ι → Type) [∀ i, Fintype (G i)]

omit [Fintype ι] in
private theorem integrable_of_cutoff (α : C.forms d) (i : ι) : IntegrableOn
    (fun x => realChartWeight (P.weight i) (α.val i) x (Pi.basisFun ℝ (Fin d))) (C.chart i) :=
  (integrable_chartCutoff_coefficient (C.chartOpen i) (P.smooth i) (P.compact i)
    (P.subordinate i) (α.property.1 i) (Pi.basisFun ℝ (Fin d))).integrableOn

/-- The normalized top-form integral determined by the given finite quotient
chart presentation is real linear on the actual compatible smooth forms. -/
def topIntegral : C.forms d →ₗ[ℝ] ℝ where
  toFun α := ∑ i, finiteQuotientTopIntegral (G i) (C.chart i)
    (realChartWeight (P.weight i) (α.val i))
  map_add' α β := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    unfold finiteQuotientTopIntegral realChartTopIntegral
    have hAdd : (fun x => realChartWeight (P.weight i) ((α + β).val i) x (Pi.basisFun ℝ _)) =
        fun x => realChartWeight (P.weight i) (α.val i) x (Pi.basisFun ℝ _) +
          realChartWeight (P.weight i) (β.val i) x (Pi.basisFun ℝ _) := by
      funext x
      simp [realChartWeight, smul_add]
    rw [hAdd, integral_add (P.integrable_of_cutoff α i) (P.integrable_of_cutoff β i), mul_add]
  map_smul' c α := by
    simp only [RingHom.id_apply, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    unfold finiteQuotientTopIntegral realChartTopIntegral
    have hSmul : (fun x => realChartWeight (P.weight i) ((c • α).val i) x (Pi.basisFun ℝ _)) =
        fun x => c • realChartWeight (P.weight i) (α.val i) x (Pi.basisFun ℝ _) := by
      funext x
      simp [realChartWeight]
      ac_rfl
    rw [hSmul, integral_smul]
    simp only [smul_eq_mul]
    ring

end OpenAtlasIntegralCutoff

end WP.Geometry.Cohomology
