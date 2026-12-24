import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.PhysicalRankOneDiagonalIntegrability
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.PhysicalNormalizedCellKernel
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.FixedCellKernelTransfer
import Papers.WP.Proof.Spectral.Huang.AmbientSource.AbelKernel.TruncationHilbertDiagonal
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-! On a full measured period whose area can be infinite, the actual
compact cell tests still determine the nuclear trace diagonal. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory InnerProductSpace ContinuousLinearMap
open scoped ENNReal Topology

namespace WP.V5.Spectral.SchulzeExact

open WP.V5.AmbientSpectral

variable {X I : Type*} [MetricSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] [Countable I]

omit [MetricSpace X] [SecondCountableTopology X] [BorelSpace X] in
private theorem fixed_cell_normalized_indicator_extension
    (μ : Measure X) (C : Set X) (hC : MeasurableSet C) [IsFiniteMeasure (μ.restrict C)]
    (E : Lp ℂ 2 (μ.restrict C) →ₗᵢ[ℂ] Lp ℂ 2 μ)
    (hE : ∀ f : Lp ℂ 2 (μ.restrict C), E f =ᵐ[μ] C.indicator f)
    {s : Set X} (hs : MeasurableSet s) (hsC : s ⊆ C) (hμs : μ s ≠ ∞) :
    E (normalizedCellIndicator (μ.restrict C) hs) = physicalNormalizedCell μ hs hμs := by
  let ν := μ.restrict C
  let a : Lp ℂ 2 ν := indicatorConstLp 2 hs (measure_ne_top ν s) (1 : ℂ)
  let b : Lp ℂ 2 μ := indicatorConstLp 2 hs hμs (1 : ℂ)
  have hRaw : E a = b := by
    have ha : a =ᵐ[ν] s.indicator (fun _ => (1 : ℂ)) := indicatorConstLp_coeFn
    rw [Filter.EventuallyEq,ae_restrict_iff' hC] at ha
    apply Lp.ext
    have hb : b =ᵐ[μ] s.indicator (fun _ => (1 : ℂ)) := indicatorConstLp_coeFn
    filter_upwards [hE a,ha,hb] with x hx ha' hb'
    rw [hx,hb']
    by_cases hxC : x ∈ C
    · rw [indicator_of_mem hxC,ha' hxC]
    · rw [indicator_of_notMem hxC,indicator_of_notMem (fun h => hxC (hsC h))]
  have hMeasure : ν s = μ s := by
    rw [show ν = μ.restrict C from rfl,Measure.restrict_apply hs,inter_eq_left.mpr hsC]
  have hReal : ν.real s = μ.real s := congrArg ENNReal.toReal hMeasure
  change E ((((Real.sqrt (ν.real s))⁻¹ : ℝ) : ℂ) • a) =
    (((Real.sqrt (μ.real s))⁻¹ : ℝ) : ℂ) • b
  rw [map_smul,hRaw,hReal]

set_option maxHeartbeats 1800000 in
-- Each local restriction composes with the exact original rank-one series.
omit [Countable I] in
private theorem physical_nuclear_diagonal_integral_on_compact_subset
    (μ : Measure X) [IsFiniteMeasureOnCompacts μ]
    (a b : I → Lp ℂ 2 μ) (T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)
    (hN : Summable (fun i => ‖rankOne ℂ (a i) (b i)‖))
    (hT : HasSum (fun i => rankOne ℂ (a i) (b i)) T)
    (K : X → X → ℂ) {C D : Set X} (hC : MeasurableSet C) (hD : IsCompact D) (hCD : C ⊆ D)
    (hK : ContinuousOn (Function.uncurry K) (D ×ˢ D))
    (hCell : ∀ (s : Set X) (hs : MeasurableSet s) (hμs : μ s ≠ ∞), s ⊆ C → 0 < μ s →
      let u := physicalNormalizedCell μ hs hμs
      inner ℂ u (T u) = (μ.real s)⁻¹ • (∫ x in s, ∫ y in s, K x y ∂μ ∂μ)) :
    (∫ x in C,K x x ∂μ) = ∑' i, ∫ x in C, inner ℂ (b i x) (a i x) ∂μ := by
  let ν := μ.restrict C
  let L := Lp ℂ 2 μ
  let L₀ := Lp ℂ 2 ν
  have hμC : μ C ≠ ∞ := ((measure_mono hCD).trans_lt hD.measure_lt_top).ne
  let : IsFiniteMeasure ν := ⟨by simpa only [ν,Measure.restrict_apply_univ] using hμC.lt_top⟩
  obtain ⟨E,hE⟩ := exists_fixed_cell_zero_extension μ C hC
  let U := E.toContinuousLinearMap
  let R := U.adjoint
  let T₀ := R.comp (T.comp U)
  let Φ : (L →L[ℂ] L) →L[ℂ] L₀ →L[ℂ] L₀ :=
    (compL ℂ L₀ L L₀ R).comp ((compL ℂ L₀ L L).flip U)
  let A (i : I) := R (a i)
  let B (i : I) := R (b i)
  have hΦ (i : I) : Φ (rankOne ℂ (a i) (b i)) = rankOne ℂ (A i) (B i) := by
    apply ContinuousLinearMap.ext
    intro x
    change R (rankOne ℂ (a i) (b i) (U x)) = rankOne ℂ (R (a i)) (R (b i)) x
    rw [rankOne_apply,map_smul,rankOne_apply]
    rw [show inner ℂ (b i) (U x) = inner ℂ (R (b i)) x from
      (U.adjoint_inner_left x (b i)).symm]
  have hSeries : HasSum (fun i => rankOne ℂ (A i) (B i)) T₀ := by
    have h := Φ.hasSum hT
    change HasSum (fun i => Φ (rankOne ℂ (a i) (b i))) T₀ at h
    simpa only [hΦ] using h
  have hN' : Summable (fun i => ‖rankOne ℂ (A i) (B i)‖) := by
    apply (hN.mul_left ‖Φ‖).of_nonneg_of_le (fun _ => norm_nonneg _)
    intro i
    rw [← hΦ]
    exact Φ.le_opNorm _
  obtain ⟨_,e,_⟩ := exists_hilbertBasis ℂ L₀
  have hIdentity (f : L₀) : ⇑((1 : L₀ →L[ℂ] L₀) f) =ᵐ[ν] C.indicator f := by
    filter_upwards [ae_restrict_mem hC] with x hx
    simp only [ContinuousLinearMap.one_def,ContinuousLinearMap.id_apply,indicator_of_mem hx]
  have hTrace := truncation_kernel_hasSum_rankOne_diagonal ν hC hD hCD
    e (1 : L₀ →L[ℂ] L₀) T₀ hIdentity A B hN'
    (by
      have hComp : (1 : L₀ →L[ℂ] L₀).comp (T₀.comp (1 : L₀ →L[ℂ] L₀)) = T₀ := by
        ext x
        rfl
      rw [hComp]
      exact hSeries)
    (fun _ => by simp) K hK (by
      intro s hs hsC hpos
      let v := normalizedCellIndicator ν hs
      have hμs : μ s ≠ ∞ := ((measure_mono hsC).trans_lt hμC.lt_top).ne
      have hMeasure : ν s = μ s := by
        rw [show ν = μ.restrict C from rfl,Measure.restrict_apply hs,inter_eq_left.mpr hsC]
      have hReal : ν.real s = μ.real s := congrArg ENNReal.toReal hMeasure
      have hInt : ν.restrict s = μ.restrict s := by
        rw [show ν = μ.restrict C from rfl,Measure.restrict_restrict hs,inter_eq_left.mpr hsC]
      have hNorm := fixed_cell_normalized_indicator_extension μ C hC E hE hs hsC hμs
      change inner ℂ v ((1 : L₀ →L[ℂ] L₀) (T₀ ((1 : L₀ →L[ℂ] L₀) v))) = _
      simp only [ContinuousLinearMap.one_def,ContinuousLinearMap.id_apply,T₀,comp_apply,R,
        U.adjoint_inner_right,hReal,hInt]
      rw [show U v = physicalNormalizedCell μ hs hμs from hNorm]
      have hpos' : 0 < μ s := by rwa [← hMeasure]
      exact hCell s hs hμs hsC hpos')
  have hNuc := (rankOne_series_diagonal_trace A B T₀ hN' hSeries e).2
  have hTrace' : HasSum (fun j => inner ℂ (e j) (T₀ (e j))) (∫ x in C,K x x ∂ν) := hTrace
  have hVal : (∫ x in C,K x x ∂ν) = ∑' i, inner ℂ (B i) (A i) := hTrace'.unique hNuc
  have hSubset : ν.restrict C = μ.restrict C := by
    rw [show ν = μ.restrict C from rfl,Measure.restrict_restrict hC,inter_self]
  rw [show (∫ x in C,K x x ∂μ) = (∫ x in C,K x x ∂ν) from by rw [hSubset],hVal]
  apply tsum_congr
  intro i
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [fixed_cell_zero_extension_adjoint_readout μ C hC E hE (a i),
    fixed_cell_zero_extension_adjoint_readout μ C hC E hE (b i)] with x hx hy
  change inner ℂ (E.toContinuousLinearMap.adjoint (b i) x)
    (E.toContinuousLinearMap.adjoint (a i) x) = _
  rw [hx,hy]

set_option maxHeartbeats 1200000 in
-- Restricted measures and the global absolutely summable diagonal use different carriers.
/-- On a noncompact physical period, the continuous kernel on compact
cells of its active region has the trace of the original signed operator. -/
theorem physical_nuclear_diagonal_of_compact_supported_cell_readouts
    (μ : Measure X) [IsFiniteMeasureOnCompacts μ]
    {J : Type*} (basis : HilbertBasis J ℂ (Lp ℂ 2 μ))
    (a b : I → Lp ℂ 2 μ) (T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)
    (ha : Summable (fun i => ‖a i‖ ^ 2)) (hb : Summable (fun i => ‖b i‖ ^ 2))
    (hT : HasSum (fun i => rankOne ℂ (a i) (b i)) T)
    (K : X → X → ℂ) (U : Set X) (D : ℕ → Set X)
    (hD : ∀ n, IsCompact (D n)) (hDU : ∀ n, D n ⊆ U)
    (hCover : U ⊆ ⋃ n, D n) (hK : ContinuousOn (Function.uncurry K) (U ×ˢ U))
    (hOff : ∀ᵐ x ∂μ, x ∉ U → K x x = 0)
    (haOff : ∀ i, ∀ᵐ x ∂μ, x ∉ U → a i x = 0)
    (hCell : ∀ (D₀ : Set X), IsCompact D₀ → D₀ ⊆ U →
      ∀ (s : Set X) (hs : MeasurableSet s) (hμs : μ s ≠ ∞), s ⊆ D₀ → 0 < μ s →
      let u := physicalNormalizedCell μ hs hμs
      inner ℂ u (T u) = (μ.real s)⁻¹ • (∫ x in s, ∫ y in s, K x y ∂μ ∂μ)) :
    Integrable (fun x => K x x) μ ∧
      HasSum (fun j => inner ℂ (basis j) (T (basis j))) (∫ x,K x x ∂μ) := by
  let P (i : I) (x : X) := inner ℂ (b i x) (a i x)
  let G (x : X) := ∑' i, P i x
  obtain ⟨hG,hGS⟩ := physical_rankOne_diagonal_integrable μ a b ha hb
  have hN : Summable (fun i => ‖rankOne ℂ (a i) (b i)‖) := by
    refine ((ha.add hb).div_const 2).of_nonneg_of_le (fun _ => norm_nonneg _) fun i => ?_
    rw [norm_rankOne]
    change ‖a i‖ * ‖b i‖ ≤ (‖a i‖ ^ 2 + ‖b i‖ ^ 2) / 2
    nlinarith only [sq_nonneg (‖a i‖ - ‖b i‖)]
  have hLocal (n : ℕ) : (fun x => K x x) =ᵐ[μ.restrict (D n)] G := by
    let ν := μ.restrict (D n)
    have hD₀ : IsCompact (D n) := hD n
    have hD₁ : MeasurableSet (D n) := hD₀.measurableSet
    have hDc : ContinuousOn (fun x => K x x) (D n) := by
      apply hK.comp (continuous_id.prodMk continuous_id).continuousOn
      exact fun _ hx => ⟨hDU n hx,hDU n hx⟩
    have hLoc : Integrable (fun x => K x x) ν := hDc.integrableOn_compact hD₀
    have hGr : Integrable G ν := hG.integrableOn
    apply Integrable.ae_eq_of_forall_setIntegral_eq _ _ hLoc hGr
    intro C hC _
    let B := C ∩ D n
    have hB : MeasurableSet B := hC.inter hD₁
    have hBD : B ⊆ D n := inter_subset_right
    have hRestrict : ν.restrict C = μ.restrict B := by
      rw [show ν = μ.restrict (D n) from rfl,Measure.restrict_restrict hC]
    have hRead := physical_nuclear_diagonal_integral_on_compact_subset μ a b T hN hT K
      hB hD₀ hBD (hK.mono (prod_mono (hDU n) (hDU n)))
      (fun s hs hμs hsB => hCell (D n) hD₀ (hDU n) s hs hμs (hsB.trans hBD))
    change (∫ x,K x x ∂ν.restrict C) = ∫ x,G x ∂ν.restrict C
    rw [hRestrict,hRead]
    exact (hGS B).tsum_eq
  have hAll : (fun x => K x x) =ᵐ[μ] G := by
    have hEach : ∀ᵐ x ∂μ, ∀ n, x ∈ D n → K x x = G x := ae_all_iff.mpr fun n =>
      (ae_restrict_iff' (hD n).measurableSet).mp (hLocal n)
    have hZero : ∀ᵐ x ∂μ, ∀ i, x ∉ U → a i x = 0 := ae_all_iff.mpr haOff
    filter_upwards [hEach,hOff,hZero] with x hx hOff' hZero'
    by_cases hxU : x ∈ U
    · obtain ⟨n,hn⟩ := mem_iUnion.mp (hCover hxU)
      exact hx n hn
    · rw [hOff' hxU]
      simp only [G,P,hZero' _ hxU,inner_zero_right,tsum_zero]
  have hSum := (rankOne_series_diagonal_trace a b T hN hT basis).2
  refine ⟨hG.congr hAll.symm,?_⟩
  have hVal : (∑' i, inner ℂ (b i) (a i)) = ∫ x,K x x ∂μ := by
    have hG₀ : (∑' i, inner ℂ (b i) (a i)) = ∫ x,G x ∂μ := by
      simpa only [← L2.inner_def,Measure.restrict_univ] using (hGS univ).tsum_eq
    exact hG₀.trans (integral_congr_ae hAll.symm)
  exact hVal ▸ hSum

/-- A global normalized cell readout also gives the actual signed period trace. -/
theorem physical_nuclear_diagonal_of_compact_cell_readouts
    (μ : Measure X) [IsFiniteMeasureOnCompacts μ]
    {J : Type*} (basis : HilbertBasis J ℂ (Lp ℂ 2 μ))
    (a b : I → Lp ℂ 2 μ) (T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)
    (ha : Summable (fun i => ‖a i‖ ^ 2)) (hb : Summable (fun i => ‖b i‖ ^ 2))
    (hT : HasSum (fun i => rankOne ℂ (a i) (b i)) T)
    (K : X → X → ℂ) (U : Set X) (D : ℕ → Set X)
    (hD : ∀ n, IsCompact (D n)) (hDU : ∀ n, D n ⊆ U)
    (hCover : U ⊆ ⋃ n, D n) (hK : ContinuousOn (Function.uncurry K) (U ×ˢ U))
    (hOff : ∀ᵐ x ∂μ, x ∉ U → K x x = 0)
    (haOff : ∀ i, ∀ᵐ x ∂μ, x ∉ U → a i x = 0)
    (hCell : ∀ (s : Set X) (hs : MeasurableSet s) (hμs : μ s ≠ ∞), s ⊆ U → 0 < μ s →
      let u := physicalNormalizedCell μ hs hμs
      inner ℂ u (T u) = (μ.real s)⁻¹ • (∫ x in s, ∫ y in s, K x y ∂μ ∂μ)) :
    Integrable (fun x => K x x) μ ∧
      HasSum (fun j => inner ℂ (basis j) (T (basis j))) (∫ x,K x x ∂μ) := by
  exact physical_nuclear_diagonal_of_compact_supported_cell_readouts μ basis a b T ha hb hT
    K U D hD hDU hCover hK hOff haOff (fun _ _ hDU₀ s hs hμs hsD hPos =>
      hCell s hs hμs (hsD.trans hDU₀) hPos)

end WP.V5.Spectral.SchulzeExact
