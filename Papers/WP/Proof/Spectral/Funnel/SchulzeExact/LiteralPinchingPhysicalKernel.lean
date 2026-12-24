import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.LiteralPinchingKernelMeasurable
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.LiteralPinchingRowContinuity
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.LiteralPinchingRowEnvelope
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.PhysicalKernelOperator
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ContinuousPhysicalKernelRows

/-! The true separated radial cutoff uses two square-summable rows of
the original complete cyclic Green kernel. The coordinate measures are
the measured period-one area cells and the compact transition band. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory Filter
open scoped Topology lp

namespace WP.V5.Spectral.SchulzeExact

def literalPinchingFullArea : Measure (ℝ × ℝ) :=
  (volume : Measure ℝ).prod (volume.restrict (Ico (0 : ℝ) 1))

def literalPinchingBandArea (A A₁ : ℝ) : Measure (ℝ × ℝ) :=
  ((volume : Measure ℝ).restrict (Icc A A₁)).prod (volume.restrict (Ico (0 : ℝ) 1))

/-- The normal derivative is paired with the actual radial commutator
coefficient `β=(ell²+a²)κ′`, with original observer and periodized kernel. -/
def literalPinchingCutoffKernel (z : ℂ) (ell A A₁ B : ℝ) (J κ₁ κ₂ : ℝ → ℝ)
    (p : (ℝ × ℝ) × (ℝ × ℝ)) : ℂ :=
  let a := p.2.1
  let β : ℝ := (ell^2+a^2)*κ₁ a
  let β₁ : ℝ := 2*a*κ₁ a+(ell^2+a^2)*κ₂ a
  let K := literalPinchingBandRows z ell A A₁ B p
  (J p.1.1 : ℂ) * ((β₁ : ℂ)*K.1 + 2*(β : ℂ)*K.2)

/-- Each measurable physical row of the true normal cutoff is a
holomorphic reduced-half-plane scalar, including the actual cusp limit. -/
theorem analyticOnNhd_literal_pinching_cutoff_kernel_point
    (ell A A₁ B : ℝ) (he : 0 ≤ ell) (hA : 0 < A) (hBA : B < A) (J κ₁ κ₂ : ℝ → ℝ)
    (p : (ℝ × ℝ) × (ℝ × ℝ)) :
    AnalyticOnNhd ℂ (fun z => literalPinchingCutoffKernel z ell A A₁ B J κ₁ κ₂ p) {z | 1/2 < z.re} := by
  by_cases hp : p.2.1 ∈ Icc A A₁ ∧ p.1.1 ≤ B
  swap
  · simpa only [literalPinchingCutoffKernel,literalPinchingBandRows,ite_eq_right hp,mul_zero,add_zero]
      using (analyticOnNhd_const : AnalyticOnNhd ℂ (fun _ : ℂ => (0 : ℂ)) {z | 1/2 < z.re})
  let a := p.2.1
  let b := p.1.1
  let θ := p.2.2-p.1.2
  let α := Int.fract θ
  let β : ℝ := (ell^2+a^2)*κ₁ a
  let β₁ : ℝ := 2*a*κ₁ a+(ell^2+a^2)*κ₂ a
  have hα : |α| ≤ 1 := by
    rw [abs_of_nonneg (Int.fract_nonneg θ)]
    exact (Int.fract_lt_one θ).le
  have hRep : α+(Int.floor θ : ℝ)=θ := Int.fract_add_floor θ
  obtain ⟨hG,hD⟩ := analyticOnNhd_actual_separated_pinching_rows ell a b α he
    (hA.trans_le hp.1.1) ((hp.2.trans_lt hBA).trans_le hp.1.1) hα
  have hG' : (fun z => pinchingSeparatedGreenRow z ell a b θ) =
      fun z => pinchingSeparatedGreenRow z ell a b α := by
    funext z
    simpa only [hRep] using (pinching_separated_rows_add_integer z ell a b α (Int.floor θ)).1
  have hD' : (fun z => pinchingSeparatedNormalRow z ell a b θ) =
      fun z => pinchingSeparatedNormalRow z ell a b α := by
    funext z
    simpa only [hRep] using (pinching_separated_rows_add_integer z ell a b α (Int.floor θ)).2
  have hGα : AnalyticOnNhd ℂ (fun z => pinchingSeparatedGreenRow z ell a b θ) {z | 1/2 < z.re} := by
    rw [hG']
    exact hG
  have hDα : AnalyticOnNhd ℂ (fun z => pinchingSeparatedNormalRow z ell a b θ) {z | 1/2 < z.re} := by
    rw [hD']
    exact hD
  have hC (c : ℂ) : AnalyticOnNhd ℂ (fun _ : ℂ => c) {z | 1/2 < z.re} := analyticOnNhd_const
  simpa only [literalPinchingCutoffKernel,literalPinchingBandRows,ite_eq_left hp,a,b,θ,β,β₁,
    Pi.mul_apply,Pi.add_apply] using
    (hC (J b)).mul (((hC (β₁ : ℂ)).mul hGα).add ((hC (2*(β : ℂ))).mul hDα))

/-- The identical physical kernel has a product majorant. This same
bound controls both its Hilbert rows and local spectral holomorphy. -/
theorem literal_pinching_cutoff_kernel_measurable_and_bound
    (z : ℂ) (ell A A₁ B : ℝ) (hz₀ : 1/2 < z.re) (he₀ : 0 ≤ ell)
    (hA : 0 < A) (hAA : A ≤ A₁) (hBA : B < A)
    (J κ₁ κ₂ : ℝ → ℝ) (hJ : Measurable J) (hκ₁ : Measurable κ₁) (hκ₂ : Measurable κ₂)
    (C : ℝ) (hC : 0 ≤ C)
    (hCutoff : ∀ a b : ℝ, a ∈ Icc A A₁ → b ≤ B →
      ‖J b‖*(‖2*a*κ₁ a+(ell^2+a^2)*κ₂ a‖ + 2*‖(ell^2+a^2)*κ₁ a‖) ≤ C)
    (W : ℝ → ℝ)
    (hBound : ∀ a b t v : ℝ, a ∈ Icc A A₁ → b ≤ B →
      ‖pinchingSeparatedGreenRow z ell a b (t-v)‖ +
        ‖pinchingSeparatedNormalRow z ell a b (t-v)‖ ≤ ‖W b‖) :
    let K := literalPinchingCutoffKernel z ell A A₁ B J κ₁ κ₂
    Measurable K ∧ ∀ x y : ℝ × ℝ, ‖K (x,y)‖ ≤ ‖C*W x.1‖ := by
  intro K
  let w (x : ℝ × ℝ) := C*W x.1
  have hPred : Measurable K := by
    let X := (ℝ × ℝ) × (ℝ × ℝ)
    let a (x : X) := x.2.1
    have ha : Measurable a := measurable_fst.comp measurable_snd
    have hκ := hκ₁.comp ha
    have hκ' := hκ₂.comp ha
    have hℓ : Measurable (fun x : X => ell^2+(a x)^2) := measurable_const.add (ha.pow_const _)
    have hG := measurable_literal_pinching_band_rows z ell A A₁ B hz₀ he₀ hA hAA hBA
    have hb : Measurable (fun x : X => x.1.1) := measurable_fst.comp measurable_fst
    have hObs := Complex.continuous_ofReal.measurable.comp (hJ.comp hb)
    have hβ := Complex.continuous_ofReal.measurable.comp (hℓ.mul hκ)
    have hTwoA : Measurable (fun x : X => (2 : ℝ)*a x) := measurable_const.mul ha
    have hβ' := Complex.continuous_ofReal.measurable.comp ((hTwoA.mul hκ).add (hℓ.mul hκ'))
    exact hObs.mul ((hβ'.mul (measurable_fst.comp hG)).add
      ((measurable_const (a := (2 : ℂ))).mul hβ |>.mul (measurable_snd.comp hG)))
  have hNorm (x y : ℝ × ℝ) : ‖K (x,y)‖ ≤ ‖w x‖ := by
    by_cases h : y.1 ∈ Icc A A₁ ∧ x.1 ≤ B
    swap
    · simp only [K,literalPinchingCutoffKernel,literalPinchingBandRows,ite_eq_right h,
        mul_zero,add_zero,norm_zero,norm_nonneg]
    let β : ℝ := (ell^2+y.1^2)*κ₁ y.1
    let β₁ : ℝ := 2*y.1*κ₁ y.1+(ell^2+y.1^2)*κ₂ y.1
    let G := pinchingSeparatedGreenRow z ell y.1 x.1 (y.2-x.2)
    let D := pinchingSeparatedNormalRow z ell y.1 x.1 (y.2-x.2)
    have hK : K (x,y) = (J x.1 : ℂ)*((β₁ : ℂ)*G+2*(β : ℂ)*D) := by
      simp only [K,literalPinchingCutoffKernel,literalPinchingBandRows,ite_eq_left h,β,β₁,G,D]
    simp only [hK,w,norm_mul,Complex.norm_real,Real.norm_of_nonneg hC]
    calc
      _ ≤ ‖J x.1‖*(‖β₁‖*‖G‖+2*‖β‖*‖D‖) := by
        refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)).trans_eq ?_
        simp only [norm_mul,Complex.norm_real,Complex.norm_two]
      _ ≤ (‖J x.1‖*(‖β₁‖+2*‖β‖))*(‖G‖+‖D‖) := by
        rw [mul_assoc ‖J x.1‖]
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg (J x.1))
        nlinarith only [mul_nonneg (norm_nonneg β₁) (norm_nonneg D),
          mul_nonneg (norm_nonneg β) (norm_nonneg G)]
      _ ≤ C*‖W x.1‖ := mul_le_mul (hCutoff y.1 x.1 h.1 h.2)
        (hBound y.1 x.1 y.2 x.2 h.1 h.2) (by positivity) hC
  exact ⟨hPred,hNorm⟩

/-- A local common physical majorant gives the true cutoff operator with
continuous square-summable rows on the actual measured period cells. -/
theorem exists_literal_pinching_cutoff_hilbert_rows {T I : Type*} [TopologicalSpace T]
    [FirstCountableTopology T] [Countable I]
    (z : T → ℂ) (ell : T → ℝ) (hz : Continuous z) (he : Continuous ell)
    (hz₀ : ∀ p, 1/2 < (z p).re) (he₀ : ∀ p, 0 ≤ ell p)
    (A A₁ B : ℝ) (hA : 0 < A) (hAA : A ≤ A₁) (hBA : B < A)
    (hOpen : ∀ p, ell p = 0 → B ≤ A/2 ∧ B < 1)
    (J κ₁ κ₂ : ℝ → ℝ) (hJ : Measurable J) (hκ₁ : Measurable κ₁) (hκ₂ : Measurable κ₂)
    (C : ℝ) (hC : 0 ≤ C)
    (hCutoff : ∀ (p : T) (a b : ℝ), a ∈ Icc A A₁ → b ≤ B →
      ‖J b‖*(‖2*a*κ₁ a+((ell p)^2+a^2)*κ₂ a‖ + 2*‖((ell p)^2+a^2)*κ₁ a‖) ≤ C)
    (W : ℝ → ℝ) (hW : MemLp W 2 volume)
    (hBound : ∀ (p : T) (a b t v : ℝ), a ∈ Icc A A₁ → b ≤ B →
      ‖pinchingSeparatedGreenRow (z p) (ell p) a b (t-v)‖ +
        ‖pinchingSeparatedNormalRow (z p) (ell p) a b (t-v)‖ ≤ ‖W b‖)
    (e : HilbertBasis I ℂ (Lp ℂ 2 (literalPinchingBandArea A A₁))) :
    let μ := literalPinchingFullArea
    let ν := literalPinchingBandArea A A₁
    let K (p : T) := literalPinchingCutoffKernel (z p) (ell p) A A₁ B J κ₁ κ₂
    ∃ L : T → Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 μ,
      (∀ p (f : Lp ℂ 2 ν), L p f =ᵐ[μ] fun x => ∫ y, K p (x,y)*f y ∂ν) ∧
      ∃ U : T → lp (fun _ : I => Lp ℂ 2 μ) 2, Continuous U ∧ ∀ p i, U p i = L p (e i) := by
  dsimp only
  let μ := literalPinchingFullArea
  let ν := literalPinchingBandArea A A₁
  let K (p : T) := literalPinchingCutoffKernel (z p) (ell p) A A₁ B J κ₁ κ₂
  let w (x : ℝ × ℝ) := C*W x.1
  letI : SigmaFinite μ := by
    unfold μ literalPinchingFullArea
    infer_instance
  letI : IsFiniteMeasure ν := by
    unfold ν literalPinchingBandArea
    infer_instance
  have hKernel (p : T) := literal_pinching_cutoff_kernel_measurable_and_bound
    (z p) (ell p) A A₁ B (hz₀ p) (he₀ p) hA hAA hBA J κ₁ κ₂ hJ hκ₁ hκ₂
    C hC (hCutoff p) W (hBound p)
  have hPred (p : T) : Measurable (K p) := (hKernel p).1
  have hNorm (p : T) (x y : ℝ × ℝ) : ‖K p (x,y)‖ ≤ ‖w x‖ := (hKernel p).2 x y
  have hw : MemLp w 2 μ := by
    change MemLp (C • fun x : ℝ × ℝ => W x.1) 2 μ
    exact (hW.comp_fst ((volume : Measure ℝ).restrict (Ico (0 : ℝ) 1))).const_smul C
  have hOne : MemLp (fun _ : ℝ × ℝ => (1 : ℝ)) 2 ν := memLp_const _
  have hOperators (p : T) := exists_physical_product_kernel_operator μ ν (K p) (hPred p)
    w (fun _ => 1) hw hOne (fun x y => by simpa only [norm_one,mul_one] using hNorm p x y)
  choose L hL using fun p => (hOperators p).2.2
  have hP (p : T) (v : (ℝ × ℝ) × (ℝ × ℝ)) : ContinuousAt (fun q => K q v) p := by
    by_cases hv : v.2.1 ∈ Icc A A₁ ∧ v.1.1 ≤ B
    · have h₁ : 0 < v.2.1 := hA.trans_le hv.1.1
      have h₂ : v.1.1 < v.2.1 := (hv.2.trans_lt hBA).trans_le hv.1.1
      have h₃ (h : ell p = 0) : v.1.1 ≤ v.2.1/2 ∧ v.1.1 < 1 := by
        obtain ⟨hB,hB'⟩ := hOpen p h
        exact ⟨(hv.2.trans hB).trans (by linarith only [hv.1.1]),hv.2.trans_lt hB'⟩
      obtain ⟨hG,hD⟩ := continuousAt_actual_pinching_rows p z ell hz.continuousAt he.continuousAt
        (hz₀ p) he₀ v.2.1 v.1.1 (v.2.2-v.1.2) h₁ h₂ h₃
      have hEll : ContinuousAt (fun q => (ell q)^2+v.2.1^2) p := (he.continuousAt.pow 2).add continuousAt_const
      have hβ := Complex.continuous_ofReal.continuousAt.comp (hEll.mul_const (κ₁ v.2.1))
      have hβ₀ : ContinuousAt (fun _ : T => 2*v.2.1*κ₁ v.2.1) p := continuousAt_const
      have hβ' := Complex.continuous_ofReal.continuousAt.comp
        (hβ₀.add (hEll.mul_const (κ₂ v.2.1)))
      have hC (c : ℂ) : ContinuousAt (fun _ : T => c) p := continuousAt_const
      have h := (hC (J v.1.1)).mul ((hβ'.mul hG).add (((hC 2).mul hβ).mul hD))
      refine h.congr (Eventually.of_forall fun q => ?_)
      simp only [K,literalPinchingCutoffKernel,literalPinchingBandRows,ite_eq_left hv,
        Function.comp_def,Pi.mul_apply,Pi.add_apply]
    · simpa only [K,literalPinchingCutoffKernel,literalPinchingBandRows,ite_eq_right hv,
        mul_zero,add_zero] using (continuousAt_const : ContinuousAt (fun _ : T => (0 : ℂ)) p)
  have hW₂ := (memLp_two_iff_integrable_sq_norm hw.aestronglyMeasurable).mp hw
  have hConst : Integrable (fun _ : ℝ × ℝ => (1 : ℝ)) ν := integrable_const _
  refine ⟨L,hL,?_⟩
  apply exists_continuous_physical_kernel_rows μ ν e K (fun p => (hOperators p).1)
    (fun p => (hOperators p).2.1) L hL (fun p => Eventually.of_forall (hP p))
  intro p
  refine ⟨fun v => 4*‖w v.1‖^2,?_,?_⟩
  · simpa only [mul_one] using (hW₂.mul_prod hConst).const_mul 4
  · exact Eventually.of_forall fun q => Eventually.of_forall fun v => by
      have hh := (norm_sub_le (K q v) (K p v)).trans (add_le_add (hNorm q v.1 v.2) (hNorm p v.1 v.2))
      calc
        _ ≤ (‖w v.1‖ + ‖w v.1‖)^2 := pow_le_pow_left₀ (norm_nonneg _) hh _
        _ = _ := by ring

end WP.V5.Spectral.SchulzeExact
