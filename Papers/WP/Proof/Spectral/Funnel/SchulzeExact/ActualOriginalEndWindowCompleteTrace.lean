import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualOriginalEndWindowEnvelopes
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualOriginalEndWindowBandMatrices
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualOriginalEndInitialTrace

/-! The original comparisons on the three chosen ends give the moving
analytic end trace on every physical window. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory InnerProductSpace ContinuousLinearMap
open scoped MatrixGroups UpperHalfPlane NNReal ComplexConjugate ENNReal Topology

namespace WP.V5.Spectral.SchulzeExact

open WP.Geometry.HyperbolicModel WP.V5.Spectral.ModelZeta
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next
open WP.V5.Task2.CriticalMoving.ActualOperator WP.V5.Task2.CriticalMoving.PartialSpectral
open WP.V5.Stage1.GoodPantsLowerCount WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm

local instance (s : ℝ≥0) : DiscreteTopology (sourceGroup s) := literalNormalSourceFamily.discrete s
local instance (s : ℝ≥0) : IsCancelSMul (sourceGroup s) ℍ := literalNormalSourceFamily.free s

/-- The actual original resolvent exists throughout the right
half-plane away from the small energy. -/
theorem actual_normal_resolvent_at_right_spectral_away_from_pole
    (s : ℝ≥0) (z : RightSpectralParameter)
    (hNe : z.val * (1 - z.val) ≠ (modelEnergy s.val : ℂ)) :
    IsResolventAt (normalSourceOperator literalNormalSourceFamily s) (z.val * (1 - z.val)) := by
  let A := normalSourceOperator literalNormalSourceFamily s
  let β := z.val * (1 - z.val)
  change IsResolventAt A β
  by_cases hIm : β.im = 0
  · have hq : β.re < (1 / 4 : ℝ) := right_real_spectral_parameter_lt_quarter z.val z.property
      ((right_spectral_parameter_real_iff z.val z.property).mp hIm)
    have hE : β.re ∉ essentialRealSpectrum A := fun h =>
      hq.not_ge (actual_normal_essentialRealSpectrum_subset_quarter literalNormalSourceFamily s h)
    have hReal : (β.re : ℂ) = β := Complex.ext (by simp) (by simpa using hIm.symm)
    have hNo : β.re ∉ realSpectrum A := by
      intro he
      have hEig := ((mem_realSpectrum_iff_isIsolatedFiniteMultiplicityEigenvalue A hE).mp he).1
      exact hNe (hReal.symm.trans (congrArg (fun t : ℝ => (t : ℂ))
        (((actual_normal_small_spectral_data literalNormalSourceFamily s).1 β.re hq).mp hEig)))
    rw [← hReal]
    exact not_not.mp hNo
  · exact actual_laplacian_has_nonreal_resolvent (sourceGroup s)
      (literalNormalSourceFamily.graph s) β hIm

set_option maxHeartbeats 1800000 in
private theorem actual_original_end_window_signed_trace
    (S : Set ℝ≥0) (j : Fin 3) (A B e m A₁ B₁ A₂ B₂ : ℝ)
    (P : ∀ s : S, ActualCompleteGreenWindowSlice s.val A B e m A₁ B₁ A₂ B₂)
    (L : ActualOriginalEndCutoffLevels) (O : ActualOriginalEndWindowOperators S j A B e m A₁ B₁ A₂ B₂ P L)
    (s : S) (r w : ℝ) (hr : 1 < r) (hw : 1 < w) :
    let G := actualWindowEndInitialIntegrand s.val A B e m A₁ B₁ A₂ B₂ (P s) j r w
    let D := OrbitSurface.fundamentalDomain (sourceGroup s.val)
    IntegrableOn G D ∧ HasSum (fun i => inner ℂ (O.basis i)
      (((O.factor s).comparison (r : ℂ) - (O.factor s).comparison (w : ℂ)) (O.basis i))) (∫ y in D,G y) := by
  classical
  let μ := literalPinchingBandArea L.kappaInner L.outerOuter
  let : Countable O.bandIndex := O.bandCountable
  have hSq (v : lp (fun _ : O.index => Lp ℂ 2 μ) 2) : Summable (fun i => ‖v i‖ ^ 2) := by
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using
      (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mp v.property
  have hX (x : ℝ) (hx : x ∈ ({r,w} : Set ℝ)) : 1 < x := by
    rcases mem_insert_iff.mp hx with h | h
    · exact h ▸ hr
    · exact mem_singleton_iff.mp h ▸ hw
  let z (x : ℝ) (hx : x ∈ ({r,w} : Set ℝ)) : RightSpectralParameter :=
    ⟨(x : ℂ),by
      change (1 / 2 : ℝ) < (x : ℂ).re
      rw [Complex.ofReal_re]
      linarith only [hX x hx]⟩
  have hK (x : ℝ) (hx : x ∈ ({r,w} : Set ℝ)) :
      Summable (fun i => ‖(O.K s (x : ℂ)).adjoint (O.basis i)‖ ^ 2) :=
    (hSq (O.firstRows (s,z x hx))).congr (fun i => by
      rw [O.firstRowsReadout (s,z x hx) i])
  have hM (x : ℝ) (hx : x ∈ ({r,w} : Set ℝ)) :
      Summable (fun i => ‖(O.M s (x : ℂ)).adjoint (O.basis i)‖ ^ 2) :=
    (hSq (O.secondRows (s,z x hx))).congr (fun i => by
      rw [O.secondRowsReadout (s,z x hx) i,show (z x hx).val = (x : ℂ) from rfl,Complex.conj_ofReal])
  have h := (O.factor s).initial_trace (P s) O.bandBasis O.basis r w hr hw hK hM
    (fun x hx f => O.firstKernelOff s (z x hx) f)
  exact h


set_option maxHeartbeats 1800000 in
private theorem actual_original_end_window_spectral_identity
    (S : Set ℝ≥0) (j : Fin 3) (A B e m A₁ B₁ A₂ B₂ : ℝ)
    (P : ∀ s : S, ActualCompleteGreenWindowSlice s.val A B e m A₁ B₁ A₂ B₂)
    (L : ActualOriginalEndCutoffLevels) (O : ActualOriginalEndWindowOperators S j A B e m A₁ B₁ A₂ B₂ P L)
    (s : S) (z : RightSpectralParameter) (hz : z.val * (1 - z.val) ≠ (modelEnergy s.val.val : ℂ)) :
    let R := partialResolvent (normalSourceOperator literalNormalSourceFamily s.val) (z.val * (1 - z.val))
    actualEndPhysicalRelativeOperator s.val (O.factor s).observation ((O.factor s).modelComparison z.val) z.val =
      (O.K s z.val).comp (((O.factor s).band.comp (R.comp (O.factor s).band.adjoint)).comp
        (O.M s (conj z.val)).adjoint) := by
  rw [← (O.factor s).comparison_eq_physical z.val]
  have hSpectral := (O.factor s).spectralIdentity z.val z.property
    (actual_normal_resolvent_at_right_spectral_away_from_pole s.val z hz)
  simpa only [ActualOriginalEndFactorization.comparison,comp_assoc] using hSpectral

set_option maxHeartbeats 3600000 in
-- The fixed and original quotient Hilbert spaces share the same moving compact band.
/-- The three measured original end traces assemble on the chosen
physical partition with the actual observed normalized mode. -/
theorem actual_original_end_trace_on_compact_window
    (S : Set ℝ≥0) (hS : IsCompact S) (w : ℝ) (hw : 1 < w)
    (A B e m A₁ B₁ A₂ B₂ : ℝ)
    (P : ∀ s : S, ActualCompleteGreenWindowSlice s.val A B e m A₁ B₁ A₂ B₂)
    (hB : 0 < B) (hBA : B < A) (he : 0 < e) (hem : e < m) (hm : m ≤ 1 / 16)
    (hAB₁ : A < B₁) (hB₁A₁ : B₁ < A₁) (hA₁B₂ : A₁ < B₂) (hB₂A₂ : B₂ < A₂)
    (u : ∀ s : ℝ≥0, normalSourceHilbert literalNormalSourceFamily s)
    (hu : ∀ s ∈ S, ‖u s‖ = 1)
    (huP : ∀ s ∈ S,
      normalSourcePoleProjection literalNormalSourceFamily s = rankOne ℂ (u s) (u s))
    (hWindow : ∀ j,
      let L := actualOriginalEndCutoffLevels j A B e m A₁ B₁ A₂ B₂
      (∀ s : S, actualOriginalEndLength s.val j = 0 →
        L.observerOuter < L.kappaInner / 2 ∧ L.observerOuter < 1) ∧
        ActualOriginalEndWindowEnvelope S j L) :
    ActualGreenWindowEndTrace S w A B e m A₁ B₁ A₂ B₂ P u := by
  classical
  apply actual_green_window_end_trace_of_analytic_band_readouts S hS w hw A B e m A₁ B₁ A₂ B₂ P u
  intro j
  let L := actualOriginalEndCutoffLevels j A B e m A₁ B₁ A₂ B₂
  obtain ⟨O⟩ := exists_actual_original_end_window_operators S hS j A B e m A₁ B₁ A₂ B₂ P
    hB hBA he hem hm hAB₁ hB₁A₁ hA₁B₂ hB₂A₂ (hWindow j).1 (hWindow j).2
  have hA : 0 < L.kappaInner := by
    obtain ⟨hO,hOL,hLA,_,_,_⟩ := actual_original_end_cutoff_level_order j A B e m A₁ B₁ A₂ B₂
      hB hBA he hem hm hAB₁ hB₁A₁ hA₁B₂ hB₂A₂
    exact hO.trans (hOL.trans hLA)
  have hPQM := actual_original_end_window_band_matrices S j A B e m A₁ B₁ A₂ B₂ P L O hS hA
  let C (s : S) (z : RightSpectralParameter) := (O.factor s).modelComparison z.val
  have hC (s : S) : Continuous (C s) := (O.factor s).analytic_modelComparison.continuousOn.domRestrict
  have hMass (s : S) : ‖(O.factor s).observation (u s.val)‖ ^ 2 =
      actualGreenObservedModeMass s.val ((P s).ends j) (u s.val) :=
    ((O.factor s).observed_mode_mass ((P s).supportEnd j) (u s.val)).2
  refine exists_actual_original_analytic_end_band_readout S hS w hw A B e m A₁ B₁ A₂ B₂ j P u hu huP
    O.basis O.K O.M O.KAnalytic O.MAnalytic O.firstRows O.secondRows O.firstRowsContinuous
    O.secondRowsContinuous O.firstRowsReadout O.secondRowsReadout (fun s => (O.factor s).band)
    (fun s => (O.factor s).bandContractive) (fun s => (O.factor s).bandAdjointIsometry)
    (fun f g => (hPQM f g).1) (fun f g => (hPQM f g).2)
    (fun s => (O.factor s).observation) C hC hMass ?_ ?_
  · exact actual_original_end_window_spectral_identity S j A B e m A₁ B₁ A₂ B₂ P L O
  · intro s r hr
    have h := actual_original_end_window_signed_trace S j A B e m A₁ B₁ A₂ B₂ P L O s r w hr hw
    change _ ∧ HasSum (fun i => inner ℂ (O.basis i)
      ((actualEndPhysicalRelativeOperator s.val (O.factor s).observation
          ((O.factor s).modelComparison (r : ℂ)) (r : ℂ) -
        actualEndPhysicalRelativeOperator s.val (O.factor s).observation
          ((O.factor s).modelComparison (w : ℂ)) (w : ℂ)) (O.basis i))) _
    simpa only [(O.factor s).comparison_eq_physical] using h

/-- Every waist has the original complete local Green partition with
its measured end trace, including at the actual opening parameter. -/
theorem actual_original_end_traces_cover_all_waists
    (w : ℝ) (hw : 1 < w) (u : ∀ s : ℝ≥0, normalSourceHilbert literalNormalSourceFamily s)
    (hu : ∀ s, ‖u s‖ = 1)
    (huP : ∀ s, normalSourcePoleProjection literalNormalSourceFamily s = rankOne ℂ (u s) (u s))
    (s₀ : ℝ≥0) : ∃ (S : Set ℝ≥0) (A B e m A₁ B₁ A₂ B₂ : ℝ),
      IsCompact S ∧ S ∈ 𝓝 s₀ ∧ 0 < B ∧ B < A ∧ 0 < e ∧ e < m ∧ m < 1 / 4 ∧
      ∃ P : ∀ s : S, ActualCompleteGreenWindowSlice s.val A B e m A₁ B₁ A₂ B₂,
        ActualGreenWindowEndTrace S w A B e m A₁ B₁ A₂ B₂ P u := by
  classical
  by_cases hZero : s₀ = 0
  · subst s₀
    obtain ⟨S,hS,hN,hP⟩ := exists_actual_complete_green_window_near_zero
    let T := S ∩ Iic (1 / 64 : ℝ≥0)
    have hT : IsCompact T := hS.inter_right isClosed_Iic
    have hTN : T ∈ 𝓝 (0 : ℝ≥0) := Filter.inter_mem hN (Iic_mem_nhds (by norm_num))
    let P (s : T) := Classical.choice (hP ⟨s.val,s.property.1⟩)
    refine ⟨T,1/32,1/64,1/128,1/64,3/32,5/64,5/32,1/8,hT,hTN,
      by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,P,?_⟩
    exact actual_original_end_trace_on_compact_window T hT w hw _ _ _ _ _ _ _ _ P
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) u (fun s _ => hu s) (fun s _ => huP s)
      (fun j => actual_short_original_end_window_envelopes T (fun s => s.property.2) j)
  · have hs₀ : 0 < s₀.val := NNReal.coe_pos.mpr (zero_lt_iff.mpr hZero)
    obtain ⟨S,A,B,e,m,A₁,B₁,A₂,B₂,hS,hN,hB,hBA,he,hem,hm,hAB₁,hB₁A₁,hA₁B₂,hB₂A₂,hPos,hP⟩ :=
      exists_actual_complete_green_window_of_positive s₀ hs₀
    let P (s : S) := Classical.choice (hP s)
    refine ⟨S,A,B,e,m,A₁,B₁,A₂,B₂,hS,hN,hB,hBA,he,hem,hm.trans_lt (by norm_num),P,?_⟩
    exact actual_original_end_trace_on_compact_window S hS w hw A B e m A₁ B₁ A₂ B₂ P
      hB hBA he hem hm hAB₁ hB₁A₁ hA₁B₂ hB₂A₂ u (fun s _ => hu s) (fun s _ => huP s)
      (fun j => actual_positive_original_end_window_envelopes S hS ⟨s₀,mem_of_mem_nhds hN⟩ hPos j
        A B e m A₁ B₁ A₂ B₂ hB hBA he hem hm hAB₁ hB₁A₁ hA₁B₂ hB₂A₂)

end WP.V5.Spectral.SchulzeExact
