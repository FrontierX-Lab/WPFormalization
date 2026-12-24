import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualCyclicModelGreenMeasured
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.LiteralPinchingBandIntegrability
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.PhysicalEndPartitionCutoff

/-! Integration by parts against the true original compact graph
produces the physical Hilbert kernel from the actual model inverse. -/

noncomputable section
set_option autoImplicit false

open Set Filter MeasureTheory InnerProductSpace
open scoped MatrixGroups UpperHalfPlane Topology

namespace WP.V5.Spectral.SchulzeExact

open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving
open WP.V5.Task2.CriticalMoving.ActualOperator WP.V5.Task2.CriticalMoving.PartialSpectral

private theorem exists_literal_transition_test_cutoff (C A A₁ : ℝ) (hCA : C < A) :
    ∃ ξ : ℝ → ℂ, ContDiff ℝ 1 ξ ∧ tsupport ξ ⊆ Ioi C ∧
      ∀ a ∈ Icc A A₁, ξ =ᶠ[𝓝 a] fun _ => (1 : ℂ) := by
  let L := (2*C+A)/3
  let R := (C+2*A)/3
  have hCL : C < L := by dsimp only [L]; linarith
  have hLR : L < R := by dsimp only [L,R]; linarith
  have hRA : R < A := by dsimp only [R]; linarith
  let ξ (a : ℝ) : ℂ := physicalEndExteriorCutoff L R a
  have hξ : ContDiff ℝ 1 ξ := by
    exact (Complex.ofRealCLM.contDiff.comp (physical_end_cutoffs_contDiff L R).1).of_le (by simp)
  refine ⟨ξ,hξ,?_,?_⟩
  · have hS : tsupport ξ ⊆ Ici L := by
      apply closure_minimal _ isClosed_Ici
      intro a ha
      by_contra hn
      have h := (physical_end_cutoffs_left hLR (le_of_not_ge hn)).1
      exact ha (by simp [ξ,h])
    exact hS.trans (fun a ha => hCL.trans_le ha)
  · intro a ha
    filter_upwards [Ioi_mem_nhds (hRA.trans_le ha.1)] with x hx
    simp only [ξ,(physical_end_cutoffs_right hLR hx.le).1,Complex.ofReal_one]

/-- The original compact graph commutator, in an actual measure
preserving cyclic period coordinate, yields the literal initial Green
kernel applied to the compact transition-band test. -/
theorem actual_cyclic_graph_kernel_pair
    (H : Subgroup SL(2,ℝ)) [DiscreteTopology H] [IsCancelSMul H ℍ]
    (g : SL(2,ℝ)) (hH : H = Subgroup.zpowers g)
    (hG : GraphSingleValued (closedDifferentialGraph H))
    (ell A A₁ B : ℝ) (he : 0 ≤ ell) (hA : 0 < A) (hAA : A ≤ A₁) (hBA : B < A)
    (hOpening : ell = 0 → B < A/2 ∧ B < 1) (r : ℝ) (hr : 1 < r)
    (U : Set (ℝ × ℝ)) (hU : MeasurableSet U)
    (hBandU : Icc A A₁ ×ˢ (univ : Set ℝ) ⊆ U)
    (q : ℝ × ℝ → OrbitSurface H)
    (hq : MeasurePreserving q (literalPinchingFullArea.restrict U) (OrbitSurface.area H))
    (u : ℝ × ℝ → ℂ) (hu : ContDiff ℝ 1 u)
    (κ J : ℝ → ℝ) (hκ : ContDiff ℝ 2 κ) (hκK : HasCompactSupport (deriv κ))
    (hκBand : tsupport (deriv κ) ⊆ Icc A A₁) (hJ : ∀ b > B, J b = 0)
    (d v : ActualPDE.Surface H → ℂ) (hd : Continuous d) (hv : Continuous v)
    (hdK : HasCompactSupport d) (hvK : HasCompactSupport v)
    (hdL : MemLp d 2 (ActualPDE.surfaceArea H)) (hvL : MemLp v 2 (ActualPDE.surfaceArea H))
    (M : ℝ) (hM : ∀ x, ‖d x‖ ≤ M)
    (D₀ : ℝ → ℝ)
    (hW : ∀ b ≤ B, ∀ a ∈ Icc A A₁, ∀ t v : ℝ,
      ‖pinchingSeparatedGreenRow (r : ℂ) ell a b (t-v)‖ +
        ‖pinchingSeparatedNormalRow (r : ℂ) ell a b (t-v)‖ ≤ D₀ b)
    (hGraph : ∀ᵐ y ∂literalPinchingFullArea.restrict U,
      d (q y) = -physicalRadialCutoffDifferential (fun a => (ell^2+a^2)*deriv κ a)
        (fun a => u (a,y.2)) y.1)
    (hRead : ∀ᵐ x ∂literalPinchingFullArea.restrict U, x.1 ≤ B →
      ∀ᵐ y ∂literalPinchingFullArea.restrict U, y.1 ∈ Icc A A₁ →
        orbitHyperbolicGreenKernel H (r : ℂ) (q x) (q y) =
          pinchingSeparatedGreenRow (r : ℂ) ell y.1 x.1 (y.2-x.2))
    (w : ActualPDE.Surface H → ℂ) (hw : Continuous w)
    (hwCut : ∀ᵐ x ∂literalPinchingFullArea.restrict U, v (q x) = (J x.1 : ℂ)*w (q x)) :
    inner ℂ (hvL.toLp v) (partialResolvent (laplacian H hG) ((r : ℂ)*(1-(r : ℂ))) (hdL.toLp d)) =
      ∫ x, inner ℂ (w (q x))
        (∫ y, literalPinchingCutoffKernel (r : ℂ) ell A A₁ B J (deriv κ) (deriv (deriv κ))
          (x,y) * u y ∂literalPinchingBandArea A A₁) ∂literalPinchingFullArea.restrict U := by
  let μ := literalPinchingFullArea
  let β (a : ℝ) := (ell^2+a^2)*deriv κ a
  have hκ' : ContDiff ℝ 1 (deriv κ) := by
    rw [show (2 : WithTop ℕ∞) = 1+1 by norm_num,contDiff_succ_iff_deriv] at hκ
    exact hκ.2.2
  have hβ : ContDiff ℝ 1 β := (show ContDiff ℝ 1 (fun a : ℝ => ell^2+a^2) by fun_prop).mul hκ'
  have hSupp : tsupport β ⊆ Icc A A₁ :=
    (tsupport_mul_subset_right (f := fun a : ℝ => ell^2+a^2) (g := deriv κ)).trans hκBand
  have hZero (a : ℝ) (ha : a ∉ Icc A A₁) : β a = 0 ∧ deriv β a = 0 := by
    have hn : a ∉ tsupport β := fun h => ha (hSupp h)
    exact ⟨image_eq_zero_of_notMem_tsupport hn,
      image_eq_zero_of_notMem_tsupport (fun h => hn (tsupport_deriv_subset h))⟩
  rw [actual_cyclic_model_resolvent_inner_measured_period (μ.restrict U) H g hH q hq hG r hr
    d v hd hv hdK hvK hdL hvL M hM]
  apply integral_congr_ae
  filter_upwards [hRead,hwCut] with x hx hCut
  let K (a t : ℝ) := pinchingSeparatedGreenRow (r : ℂ) ell a x.1 (t-x.2)
  let Δ (y : ℝ × ℝ) := physicalRadialCutoffDifferential β (fun a => u (a,y.2)) y.1
  by_cases hxB : x.1 ≤ B
  swap
  · rw [hCut,hJ x.1 (lt_of_not_ge hxB),Complex.ofReal_zero,zero_mul,inner_zero_left]
    have hK (y : ℝ × ℝ) : literalPinchingCutoffKernel (r : ℂ) ell A A₁ B J
        (deriv κ) (deriv (deriv κ)) (x,y) = 0 := by
      simp only [literalPinchingCutoffKernel,hJ x.1 (lt_of_not_ge hxB),Complex.ofReal_zero,zero_mul]
    simp only [hK,zero_mul,integral_zero,inner_zero_right]
  have hb₀ (h : ell = 0) : x.1 ≤ 1 := hxB.trans (hOpening h).2.le
  have hSep : (if ell = 0 then max (2*x.1) 0 else max x.1 0) < A := by
    split
    · rename_i h
      exact max_lt (by linarith only [hxB,(hOpening h).1]) hA
    · exact max_lt (hxB.trans_lt hBA) hA
  have hInt : (∫ y, orbitHyperbolicGreenKernel H (r : ℂ) (q x) (q y)*d (q y) ∂μ.restrict U) =
      -(∫ y, K y.1 y.2 * Δ y ∂μ) := by
    rw [← integral_neg]
    calc
      _ = ∫ y, -(K y.1 y.2 * Δ y) ∂μ.restrict U := by
        apply integral_congr_ae
        filter_upwards [hx hxB,hGraph] with y hKernel hy
        change d (q y) = -Δ y at hy
        rw [hy]
        by_cases hyB : y.1 ∈ Icc A A₁
        · rw [hKernel hyB,mul_neg]
        · obtain ⟨h₀,h₁⟩ := hZero y.1 hyB
          simp only [Δ,physicalRadialCutoffDifferential,h₀,h₁,Complex.ofReal_zero,
            zero_mul,mul_zero,zero_add,neg_zero]
      _ = _ := by
        rw [← integral_indicator hU]
        apply integral_congr_ae
        exact Eventually.of_forall fun y => by
          by_cases hy : y ∈ U
          · rw [indicator_of_mem hy]
          · have hyB : y.1 ∉ Icc A A₁ := fun h => hy (hBandU ⟨h,mem_univ _⟩)
            obtain ⟨h₀,h₁⟩ := hZero y.1 hyB
            simp only [indicator_of_notMem hy,Δ,physicalRadialCutoffDifferential,h₀,h₁,
              Complex.ofReal_zero,zero_mul,mul_zero,zero_add,neg_zero]
  obtain ⟨ξ,hξ,hξV,hξOne⟩ := exists_literal_transition_test_cutoff _ A A₁ hSep
  have huRad (t : ℝ) : ContDiff ℝ 1 (fun a => u (a,t)) := hu.comp (contDiff_id.prodMk contDiff_const)
  have hz : 1/2 < (r : ℂ).re := by rw [Complex.ofReal_re]; linarith only [hr]
  have hI := literal_pinching_band_product_integrable (r : ℂ) ell A A₁ B x.1 x.2 hz he
    hA hAA hBA hxB hb₀ hSep β hβ hSupp u hu (D₀ x.1) (fun a ha t => hW x.1 hxB a ha t x.2)
  have hIBP := literal_pinching_separated_commutator_integral (r : ℂ) ell A A₁ B x.1 x.2 hz he
    hxB hb₀ J κ hκ hκK hκBand hSep ξ hξ hξV hξOne (fun a t => u (a,t)) huRad hI.1 hI.2
  change (∫ y, literalPinchingCutoffKernel (r : ℂ) ell A A₁ B J (deriv κ) (deriv (deriv κ))
      (x,y) * u y ∂literalPinchingBandArea A A₁) =
      -(J x.1 : ℂ) * (∫ y, K y.1 y.2 * Δ y ∂μ) at hIBP
  rw [hCut,hInt,hIBP]
  simp only [RCLike.inner_apply,map_mul,Complex.conj_ofReal]
  ring

end WP.V5.Spectral.SchulzeExact
