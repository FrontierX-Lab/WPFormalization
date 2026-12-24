import Papers.WP.Proof.Spectral.RegularizedHeatSource.PositiveLocalDoubleAverages

/-! The original continuous kernel quadratic on a difference of compact
tests expands into its four ordinary geometric pairings. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory

namespace WP.V5.Stage1.RegularizedHeat

/-- The four exact local cross terms of a continuous physical kernel. -/
theorem compact_kernel_pairing_sub_self
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasureOnCompacts μ]
    (K : X→X→ℝ) (hK : Continuous (Function.uncurry K))
    (a b : X→ℝ) (ha : Continuous a) (hb : Continuous b)
    (haC : HasCompactSupport a) (hbC : HasCompactSupport b) :
    compactKernelPairing μ K (a-b) (a-b)=
      compactKernelPairing μ K a a-compactKernelPairing μ K a b-
        compactKernelPairing μ K b a+compactKernelPairing μ K b b := by
  have hRow (c : X→ℝ) (hc : Continuous c) (hcC : HasCompactSupport c) (x : X) :
      Integrable (fun y => K x y*c y) μ := by
    apply ((hK.comp (continuous_const.prodMk continuous_id)).mul hc).integrable_of_hasCompactSupport
    apply hcC.mono'
    intro y hy
    exact subset_tsupport _ (fun h => hy (by simp [h]))
  have hRowC (c : X→ℝ) (hc : Continuous c) (hcC : HasCompactSupport c) :
      Continuous (fun x => ∫ y,K x y*c y ∂μ) := by
    rw [←continuousOn_univ]
    apply continuousOn_integral_of_compact_support (k:=tsupport c) hcC
    · exact (hK.mul (hc.comp continuous_snd)).continuousOn
    · intro x y _ hy
      rw [image_eq_zero_of_notMem_tsupport hy,mul_zero]
  let A (x : X) := ∫ y,K x y*a y ∂μ
  let B (x : X) := ∫ y,K x y*b y ∂μ
  have hAC := hRowC a ha haC
  have hBC := hRowC b hb hbC
  have hInt (c R : X→ℝ) (hc : Continuous c) (hcC : HasCompactSupport c)
      (hR : Continuous R) : Integrable (fun x => c x*R x) μ := by
    apply (hc.mul hR).integrable_of_hasCompactSupport
    apply hcC.mono'
    intro x hx
    exact subset_tsupport _ (fun h => hx (by simp [h]))
  have hAA := hInt a A ha haC hAC
  have hAB := hInt a B ha haC hBC
  have hBA := hInt b A hb hbC hAC
  have hBB := hInt b B hb hbC hBC
  have hDiff (x : X) : (∫ y,K x y*(a-b) y ∂μ)=A x-B x := by
    simp_rw [Pi.sub_apply,mul_sub]
    exact integral_sub (hRow a ha haC x) (hRow b hb hbC x)
  unfold compactKernelPairing
  simp_rw [hDiff,Pi.sub_apply]
  have he (x : X) : (a x-b x)*(A x-B x)=a x*A x-a x*B x-b x*A x+b x*B x := by ring
  simp_rw [he]
  have hE₁ := integral_add ((hAA.sub hAB).sub hBA) hBB
  have hE₂ := integral_sub (hAA.sub hAB) hBA
  have hE₃ := integral_sub hAA hAB
  simp only [Pi.sub_apply] at hE₁ hE₂ hE₃
  rw [hE₁,hE₂,hE₃]

end WP.V5.Stage1.RegularizedHeat
