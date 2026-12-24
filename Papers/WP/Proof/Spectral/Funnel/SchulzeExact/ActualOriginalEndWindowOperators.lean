import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualOriginalEndFactorization
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualPhysicalBandOperatorFromProfiles
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.CountablePhysicalBandBasis
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualNormalPoleParameter

/-! Throughout the compact original waist window both separated physical
row families and all corresponding exact original operators are chosen together. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory InnerProductSpace ContinuousLinearMap
open scoped ComplexConjugate NNReal UpperHalfPlane

namespace WP.V5.Spectral.SchulzeExact

open WP.Geometry.HyperbolicModel WP.V5.Spectral.ModelZeta
open WP.V5.Task2.CriticalMoving

private abbrev SignedAreaHilbert := Lp ℂ 2 literalPinchingFullArea
private abbrev TransitionHilbert (L : ActualOriginalEndCutoffLevels) :=
  Lp ℂ 2 (literalPinchingBandArea L.kappaInner L.outerOuter)

/-- A common local square-integrable row envelope for the actual end. -/
def ActualOriginalEndWindowEnvelope (S : Set ℝ≥0) (j : Fin 3)
    (L : ActualOriginalEndCutoffLevels) : Prop :=
  ∀ z₀ ∈ rightHalfPlane (1 / 2), ∃ D : Set ℂ, IsOpen D ∧ z₀ ∈ D ∧
    D ⊆ rightHalfPlane (1 / 2) ∧ ∃ W : ℝ → ℝ, MemLp W 2 volume ∧
      ∀ (s : S) (z : ℂ), z ∈ D → ∀ a b u v : ℝ,
        a ∈ Icc L.kappaInner L.outerOuter → b ≤ L.observerOuter →
        ‖pinchingSeparatedGreenRow z (actualOriginalEndLength s.val j) a b (u-v)‖ +
          ‖pinchingSeparatedNormalRow z (actualOriginalEndLength s.val j) a b (u-v)‖ ≤ ‖W b‖

/-- The original moving band and period operators on one selected end,
with both continuous Hilbert rows in the same ambient physical basis. -/
structure ActualOriginalEndWindowOperators
    (S : Set ℝ≥0) (j : Fin 3) (A B e m A₁ B₁ A₂ B₂ : ℝ)
    (P : ∀ s : S, ActualCompleteGreenWindowSlice s.val A B e m A₁ B₁ A₂ B₂)
    (L : ActualOriginalEndCutoffLevels) where
  index : Type
  basis : HilbertBasis index ℂ SignedAreaHilbert
  bandIndex : Type
  bandCountable : Countable bandIndex
  bandBasis : HilbertBasis bandIndex ℂ (TransitionHilbert L)
  K : S → ℂ → TransitionHilbert L →L[ℂ] SignedAreaHilbert
  M : S → ℂ → TransitionHilbert L →L[ℂ] SignedAreaHilbert
  KAnalytic : ∀ s, AnalyticOnNhd ℂ (K s) (rightHalfPlane (1 / 2))
  MAnalytic : ∀ s, AnalyticOnNhd ℂ (M s) (rightHalfPlane (1 / 2))
  firstRows : S × RightSpectralParameter → lp (fun _ : index => TransitionHilbert L) 2
  secondRows : S × RightSpectralParameter → lp (fun _ : index => TransitionHilbert L) 2
  firstRowsContinuous : Continuous firstRows
  secondRowsContinuous : Continuous secondRows
  firstRowsReadout : ∀ p i, firstRows p i = (K p.1 p.2.val).adjoint (basis i)
  secondRowsReadout : ∀ p i, secondRows p i = (M p.1 (conj p.2.val)).adjoint (basis i)
  firstKernelOff : ∀ (s : S) (z : RightSpectralParameter) f, ∀ᵐ x ∂literalPinchingFullArea,
    x.1 ∉ actualOriginalEndActive s.val j → K s z.val f x = 0
  geometry : ∀ s : S, ActualOriginalEndReferenceGeometry s.val j
    (actualPositiveGreenEndRegion s.val (P s).markedRegion j) ((P s).ends j) L
  factor : ∀ s : S, ActualOriginalEndFactorization s.val j
    (actualPositiveGreenEndRegion s.val (P s).markedRegion j) ((P s).ends j) L
    (geometry s) (K s) (M s)

set_option maxHeartbeats 3200000 in
-- Exact structural choices remain in the same actual original waist-dependent quotient.
/-- The true measured original geometry and its two analytic row
families produce a common exact operator window. -/
theorem exists_actual_original_end_window_operators
    (S : Set ℝ≥0) (hS : IsCompact S) (j : Fin 3) (A B e m A₁ B₁ A₂ B₂ : ℝ)
    (P : ∀ s : S, ActualCompleteGreenWindowSlice s.val A B e m A₁ B₁ A₂ B₂)
    (hB : 0 < B) (hBA : B < A) (he : 0 < e) (hem : e < m) (hm : m ≤ 1 / 16)
    (hAB₁ : A < B₁) (hB₁A₁ : B₁ < A₁) (hA₁B₂ : A₁ < B₂) (hB₂A₂ : B₂ < A₂) :
    let L := actualOriginalEndCutoffLevels j A B e m A₁ B₁ A₂ B₂
    (∀ s : S, actualOriginalEndLength s.val j = 0 →
      L.observerOuter < L.kappaInner / 2 ∧ L.observerOuter < 1) →
    ActualOriginalEndWindowEnvelope S j L →
    Nonempty (ActualOriginalEndWindowOperators S j A B e m A₁ B₁ A₂ B₂ P L) := by
  classical
  intro L hOpen hLocal
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  let ℓ (s : S) := actualOriginalEndLength s.val j
  have hEll : Continuous ℓ := by
    induction j using Fin.lastCases with
    | last =>
      change Continuous (fun s : S => actualOriginalEndLength s.val (Fin.last 2))
      have hc : Continuous (fun s : S => (s.val : ℝ)) :=
        continuous_subtype_val.comp continuous_subtype_val
      apply hc.congr
      intro s
      rw [actualOriginalEndLength,Fin.lastCases_last]
    | cast i =>
      change Continuous (fun s : S => actualOriginalEndLength s.val i.castSucc)
      simpa only [actualOriginalEndLength,Fin.lastCases_castSucc] using
        (continuous_const : Continuous (fun _ : S => (0 : ℝ)))
  have he₀ (s : S) : 0 ≤ ℓ s := by
    induction j using Fin.lastCases with
    | last =>
      change 0 ≤ actualOriginalEndLength s.val (Fin.last 2)
      rw [actualOriginalEndLength,Fin.lastCases_last]
      exact NNReal.coe_nonneg _
    | cast i => simp only [ℓ,actualOriginalEndLength,Fin.lastCases_castSucc,le_refl]
  obtain ⟨hO,hOL,hLA,hAB,hBC,hCD⟩ := actual_original_end_cutoff_level_order j
    A B e m A₁ B₁ A₂ B₂ hB hBA he hem hm hAB₁ hB₁A₁ hA₁B₂ hB₂A₂
  have hA : 0 < L.kappaInner := hO.trans (hOL.trans hLA)
  have hAA : L.kappaInner ≤ L.outerOuter := (hAB.trans (hBC.trans hCD)).le
  have hA₂ : 0 < L.outerInner := hA.trans (hAB.trans hBC)
  let θ := actualOriginalEndAreaCutoff j L.observerInner L.observerOuter
  let κ := actualOriginalEndAreaCutoff j L.kappaInner L.kappaOuter
  let χ := actualOriginalEndAreaCutoff j L.outerInner L.outerOuter
  have hθ := (actual_original_end_area_cutoff_profile j L.observerInner L.observerOuter hO hOL).1
  have hκ := (actual_original_end_area_cutoff_profile j L.kappaInner L.kappaOuter hA hAB).1
  have hχ := (actual_original_end_area_cutoff_profile j L.outerInner L.outerOuter hA₂ hCD).1
  have hθB (x : ℝ) : ‖θ x‖ ≤ 1 := by
    rw [Real.norm_eq_abs]
    exact actual_original_end_area_cutoff_abs_le_one j L.observerInner L.observerOuter x
  obtain ⟨I,hI,⟨e₀⟩⟩ := exists_countable_physical_band_basis L.kappaInner L.outerOuter
  let : Countable I := hI.to_subtype
  obtain ⟨J,f,_⟩ := exists_hilbertBasis ℂ SignedAreaHilbert
  have hOpen' (s : S) (hs : ℓ s = 0) : L.observerOuter ≤ L.kappaInner / 2 ∧ L.observerOuter < 1 :=
    ⟨(hOpen s hs).1.le,(hOpen s hs).2⟩
  obtain ⟨K,hKR,hKA,_,k,hk,hkRead⟩ := exists_actual_physical_band_operator_of_profiles
    ℓ hEll he₀ L.kappaInner L.outerOuter L.observerOuter hA hAA hLA hOpen' θ χ
    hθ.continuous.measurable hθB hχ hLocal e₀ f
  obtain ⟨M,hMR,hMA,_,l,hl,hlRead⟩ := exists_actual_physical_band_operator_of_profiles
    ℓ hEll he₀ L.kappaInner L.outerOuter L.observerOuter hA hAA hLA hOpen' θ κ
    hθ.continuous.measurable hθB hκ hLocal e₀ f
  let ψ (p : S × RightSpectralParameter) : S × RightSpectralParameter :=
    (p.1,⟨conj p.2.val,by
      change (1 / 2 : ℝ) < (conj p.2.val).re
      rw [Complex.conj_re]
      exact p.2.property⟩)
  have hψ : Continuous ψ := continuous_fst.prodMk
    ((Complex.continuous_conj.comp (continuous_subtype_val.comp continuous_snd)).subtype_mk _)
  let G (s : S) := Classical.choice (exists_actual_original_end_reference_geometry
    s.val j A B e m A₁ B₁ A₂ B₂ (P s) hB hBA he hem hm hAB₁ hB₁A₁ hA₁B₂ hB₂A₂)
  have hW (s : S) (r : ℝ) (hr : 1 < r) : ∃ W : ℝ → ℝ,
      ∀ b ≤ L.observerOuter, ∀ a ∈ Icc L.kappaInner L.outerOuter, ∀ t v : ℝ,
        ‖pinchingSeparatedGreenRow (r : ℂ) (ℓ s) a b (t-v)‖ +
          ‖pinchingSeparatedNormalRow (r : ℂ) (ℓ s) a b (t-v)‖ ≤ W b := by
    have hr' : (r : ℂ) ∈ rightHalfPlane (1 / 2) := by
      change (1 / 2 : ℝ) < (r : ℂ).re
      rw [Complex.ofReal_re]
      linarith
    obtain ⟨D,_,hrD,_,W,_,hW⟩ := hLocal (r : ℂ) hr'
    exact ⟨fun b => ‖W b‖,fun b hb a ha t v => hW s (r : ℂ) hrD a b t v ha hb⟩
  have hOff (s : S) (z : RightSpectralParameter) (v : TransitionHilbert L) :
      ∀ᵐ x ∂literalPinchingFullArea, x.1 ∉ actualOriginalEndActive s.val j → K s z.val v x = 0 := by
    filter_upwards [hKR s z.val z.property v] with x hx hxU
    rw [hx]
    have hZero (y : ℝ × ℝ) : literalPinchingCutoffKernel z.val (ℓ s) L.kappaInner L.outerOuter
        L.observerOuter θ (deriv χ) (deriv (deriv χ)) (x,y) = 0 :=
      actual_original_end_kernel_off_active s.val j z.val L.kappaInner L.outerOuter L.observerOuter
        θ (deriv χ) (deriv (deriv χ)) x y hxU
    simp only [hZero,zero_mul,integral_zero]
  refine ⟨⟨J,f,I,hI.to_subtype,e₀,K,M,hKA,hMA,k,l ∘ ψ,hk,hl.comp hψ,
    hkRead,fun p i => hlRead (ψ p) i,hOff,G,?_⟩⟩
  intro s
  exact Classical.choice (exists_actual_original_end_factorization s.val j _ ((P s).ends j)
    L (G s) hO hOL hLA hAB hBC hCD (hOpen s) (hW s) (K s) (M s) (hKA s) (hMA s) (hKR s) (hMR s))

end WP.V5.Spectral.SchulzeExact
