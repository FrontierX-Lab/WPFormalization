import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Analysis.Complex.Basic

/-! A continuous measured kernel is determined by its compact
physical-period integral tests, including on the diagonal. -/

noncomputable section
set_option autoImplicit false

open Set Metric Filter MeasureTheory
open scoped Topology ENNReal ComplexConjugate

namespace WP.V5.Spectral.SchulzeExact

/-- Compact indicator tests determine a continuous kernel pointwise on
the open area cell. The measure need only be positive on balls within
the cell, allowing the true fixed measure restricted to its period. -/
theorem physical_continuous_kernel_eq_of_compact_integrals
    {X : Type*} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasureOnCompacts μ]
    (U : Set X) (hU : IsOpen U)
    (hPos : ∀ x ∈ U, ∀ r > (0 : ℝ), ball x r ⊆ U → 0 < μ (ball x r))
    (K L : X × X → ℂ) (hK : ContinuousOn K (U ×ˢ U)) (hL : ContinuousOn L (U ×ˢ U))
    (hEq : ∀ V : Set X, IsCompact V → V ⊆ U →
      ∀ᵐ x ∂μ, (∫ y in V, K (x,y) ∂μ) = ∫ y in V, L (x,y) ∂μ)
    (x₀ y₀ : X) (hx₀ : x₀ ∈ U) (hy₀ : y₀ ∈ U) :
    K (x₀,y₀) = L (x₀,y₀) := by
  by_contra hNe
  let c := K (x₀,y₀) - L (x₀,y₀)
  let G (p : X × X) := (conj c * (K p - L p)).re
  have hG : ContinuousOn G (U ×ˢ U) :=
    Complex.continuous_re.comp_continuousOn ((hK.sub hL).const_mul _)
  have hc : c ≠ 0 := sub_ne_zero.mpr hNe
  have hG₀ : 0 < G (x₀,y₀) := by
    change 0 < (conj c * c).re
    rw [← Complex.normSq_eq_conj_mul_self,Complex.ofReal_re]
    exact Complex.normSq_pos.mpr hc
  let b := G (x₀,y₀) / 2
  have hb : 0 < b := half_pos hG₀
  have hN : {p | p ∈ U ×ˢ U ∧ b < G p} ∈ 𝓝 (x₀,y₀) := by
    have hU₀ : U ×ˢ U ∈ 𝓝 (x₀,y₀) := (hU.prod hU).mem_nhds ⟨hx₀,hy₀⟩
    have hG₁ : ContinuousAt G (x₀,y₀) := (hG (x₀,y₀) ⟨hx₀,hy₀⟩).continuousAt hU₀
    have hN₁ : ∀ᶠ p in 𝓝 (x₀,y₀), b < G p :=
      continuousAt_const.eventually_lt hG₁ (half_lt_self hG₀)
    exact Filter.inter_mem hU₀ hN₁
  rw [nhds_prod_eq] at hN
  obtain ⟨V,hV,W,hW,hVW⟩ := Filter.mem_prod_iff.mp hN
  obtain ⟨a,ha,hVa⟩ := Metric.mem_nhds_iff.mp hV
  obtain ⟨d,hd,hWd⟩ := Metric.mem_nhds_iff.mp hW
  let Z := closedBall y₀ (d/2)
  have hZ : IsCompact Z := isCompact_closedBall _ _
  have hZW : Z ⊆ W := (closedBall_subset_ball (half_lt_self hd)).trans hWd
  have hVaU : ball x₀ a ⊆ U := fun x hx =>
    (hVW (show (x,y₀) ∈ V ×ˢ W from ⟨hVa hx,mem_of_mem_nhds hW⟩)).1.1
  have hZU : Z ⊆ U := fun y hy =>
    (hVW (show (x₀,y) ∈ V ×ˢ W from ⟨mem_of_mem_nhds hV,hZW hy⟩)).1.2
  have hμZ : 0 < μ Z := (hPos y₀ hy₀ _ (half_pos hd)
    (ball_subset_closedBall.trans hZU)).trans_le (measure_mono ball_subset_closedBall)
  have hμV := hPos x₀ hx₀ a ha hVaU
  have hGood : ∃ x ∈ ball x₀ a,
      (∫ y in Z, K (x,y) ∂μ) = ∫ y in Z, L (x,y) ∂μ := by
    by_contra! hn
    have hz : μ (ball x₀ a) = 0 := by
      have hAe : ∀ᵐ x ∂μ, x ∉ ball x₀ a :=
        (hEq Z hZ hZU).mono (fun x h hx => hn x hx h)
      simpa only [not_not,Set.setOf_mem_eq] using (ae_iff.mp hAe)
    exact hμV.ne' hz
  obtain ⟨x,hx,hI⟩ := hGood
  have hMap : Continuous (fun y : X => (x,y)) := continuous_const.prodMk continuous_id
  have hMaps : MapsTo (fun y : X => (x,y)) Z (U ×ˢ U) := fun y hy => ⟨hVaU hx,hZU hy⟩
  have hKI : IntegrableOn (fun y => K (x,y)) Z μ :=
    ((hK.comp hMap.continuousOn hMaps).integrableOn_compact hZ)
  have hLI : IntegrableOn (fun y => L (x,y)) Z μ :=
    ((hL.comp hMap.continuousOn hMaps).integrableOn_compact hZ)
  have hGI : IntegrableOn (fun y => G (x,y)) Z μ :=
    ((hG.comp hMap.continuousOn hMaps).integrableOn_compact hZ)
  have hZero : (∫ y in Z, G (x,y) ∂μ) = 0 := by
    change (∫ y in Z, Complex.reCLM (conj c * (K (x,y)-L (x,y))) ∂μ) = 0
    have hJ : IntegrableOn (fun y => conj c * (K (x,y) - L (x,y))) Z μ :=
      (hKI.sub hLI).const_mul _
    rw [Complex.reCLM.integral_comp_comm hJ,integral_const_mul,integral_sub hKI hLI,hI,
      sub_self,mul_zero,map_zero]
  have hBound : (∫ y in Z, b ∂μ) ≤ ∫ y in Z, G (x,y) ∂μ := by
    exact setIntegral_mono_on (integrableOn_const hZ.measure_ne_top) hGI
      hZ.measurableSet (fun y hy => (hVW (show (x,y) ∈ V ×ˢ W from ⟨hVa hx,hZW hy⟩)).2.le)
  rw [hZero,setIntegral_const,smul_eq_mul] at hBound
  exact (not_le_of_gt (mul_pos (ENNReal.toReal_pos hμZ.ne' hZ.measure_ne_top) hb)) hBound

end WP.V5.Spectral.SchulzeExact
