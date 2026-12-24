import Papers.WP.Proof.Analysis.Cohomology.ActualFiniteQuotientModelStokes
import Papers.WP.Proof.Analysis.Cohomology.ActualOpenAtlasTopIntegral
import Papers.WP.Proof.Analysis.Cohomology.ActualRealExteriorCutoffProduct

/-! Applying compactly supported Stokes to the actual chart cutoffs reduces
the global differential integral to the sum of their derivative terms. -/

noncomputable section
set_option autoImplicit false

open Function MeasureTheory ContinuousAlternatingMap
open scoped BigOperators ContDiff

namespace WP.Geometry.Cohomology.OpenAtlasIntegralCutoff

variable {ι A : Type} [Fintype ι] {n : ℕ}
  {C : OpenSmoothChartArrows ι A (RealChartPoint (n + 1))}
  (P : OpenAtlasIntegralCutoff C) (G : ι → Type) [∀ i, Fintype (G i)]

omit [Fintype ι] in
private theorem chart_stokes_cutoff (α : C.forms n) (i : ι) :
    finiteQuotientTopIntegral (G i) (C.chart i)
        (realChartWeight (P.weight i) ((C.differential n α).val i)) +
      finiteQuotientTopIntegral (G i) (C.chart i)
        (realExteriorCutoffDerivative (P.weight i) (α.val i)) = 0 := by
  let E := RealChartPoint (n + 1)
  let b : Fin (n + 1) → E := Pi.basisFun ℝ (Fin (n + 1))
  let ev := ContinuousAlternatingMap.apply ℝ E ℝ b
  let cut : E → E [⋀^Fin n]→L[ℝ] ℝ := fun x => P.weight i x • α.val i x
  have hCut : ContDiff ℝ ∞ cut :=
    contDiff_chartCutoff (C.chartOpen i) (P.smooth i) (P.subordinate i) (α.property.1 i)
  have hCutOne : ContDiff ℝ 1 cut := hCut.of_le (by simp)
  have hSupp : HasCompactSupport cut := (P.compact i).smul_right
  have hSub : tsupport cut ⊆ C.chart i :=
    (tsupport_smul_subset_left (P.weight i) (α.val i)).trans (P.subordinate i)
  have hZero := finiteQuotientTopIntegral_extDeriv_eq_zero (G i) (C.chart i) cut hCutOne hSupp hSub
  let Alt := alternatizeUncurryFinCLM ℝ E ℝ (n := n)
  have hExtInt : IntegrableOn (fun x => ev (extDeriv cut x)) (C.chart i) := by
    let coefficient : E → ℝ := fun x => ev (Alt (fderiv ℝ cut x))
    have hCont : Continuous coefficient :=
      ev.continuous.comp (Alt.continuous.comp (hCutOne.continuous_fderiv one_ne_zero))
    have hCompact : HasCompactSupport coefficient :=
      ((hSupp.fderiv ℝ).comp_left Alt.map_zero).comp_left ev.map_zero
    change IntegrableOn coefficient (C.chart i)
    exact (hCont.integrable_of_hasCompactSupport (μ := volume) hCompact).integrableOn
  let first : E → ℝ :=
    fun x => ev (realChartWeight (P.weight i) ((C.differential n α).val i) x)
  let error : E → ℝ := fun x => ev (realExteriorCutoffDerivative (P.weight i) (α.val i) x)
  have hIntFirst : IntegrableOn first (C.chart i) :=
    (integrable_chartCutoff_coefficient (C.chartOpen i) (P.smooth i) (P.compact i)
      (P.subordinate i) ((C.differential n α).property.1 i) b).integrableOn
  have hProduct : (fun x => ev (extDeriv cut x)) =ᵐ[volume.restrict (C.chart i)]
      fun x => first x + error x := by
    filter_upwards [ae_restrict_mem (C.chartOpen i).measurableSet] with x hx
    have hSmooth := C.smoothAt α i hx
    simpa only [cut, first, error, realChartWeight, C.differential_apply α i hx,
      _root_.map_add] using
      congrArg ev (extDeriv_chartCutoff ((P.smooth i).differentiable (by simp) x)
        (hSmooth.differentiableAt (by simp)))
  have hIntError : IntegrableOn error (C.chart i) := by
    apply (hExtInt.sub hIntFirst).congr
    filter_upwards [hProduct] with x hx
    change ev (extDeriv cut x) - first x = error x
    rw [hx]
    abel
  unfold finiteQuotientTopIntegral realChartTopIntegral at hZero ⊢
  change (Fintype.card (G i) : ℝ)⁻¹ *
    (∫ x in C.chart i, ev (extDeriv cut x)) = 0 at hZero
  change (Fintype.card (G i) : ℝ)⁻¹ * (∫ x in C.chart i, first x) +
    (Fintype.card (G i) : ℝ)⁻¹ * (∫ x in C.chart i, error x) = 0
  rw [integral_congr_ae hProduct, integral_add hIntFirst hIntError, mul_add] at hZero
  exact hZero

/-- The compatible weighted integral of a derivative vanishes once the
derivative terms of the actual cutoff family cancel through its overlap lifts. -/
theorem topIntegral_differential_of_cutoff_cancellation (α : C.forms n)
    (hCancel : ∑ i, finiteQuotientTopIntegral (G i) (C.chart i)
      (realExteriorCutoffDerivative (P.weight i) (α.val i)) = 0) :
    P.topIntegral G (C.differential n α) = 0 := by
  have hSum := Finset.sum_eq_zero (s := Finset.univ)
    (fun i _ => P.chart_stokes_cutoff G α i)
  rw [Finset.sum_add_distrib, hCancel, add_zero] at hSum
  exact hSum

end WP.Geometry.Cohomology.OpenAtlasIntegralCutoff
