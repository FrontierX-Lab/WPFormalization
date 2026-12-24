module

public import Papers.WP.Proof.Analysis.CauchyJump.HolomorphicCauchyTransform
public import Papers.WP.Proof.Analysis.CauchyJump.SupportedParameterIntegral
public import Papers.WP.Proof.Analysis.CauchyJump.PoissonTestLimit

@[expose] public section

noncomputable section
open Set Filter MeasureTheory TopologicalSpace
open scoped ContDiff Distributions Convolution Topology

namespace WP.V5.Task2.CriticalMoving.CauchyJump

private theorem poissonDensity_sub_symm (h x y : ℝ) :
    poissonDensity h (x - y) = poissonDensity h (y - x) := by
  unfold poissonDensity
  rw [show (x - y) ^ 2 = (y - x) ^ 2 by ring]

private theorem not_on_real_support (T : SupportDistribution) {v : ℂ} (hv : v.im ≠ 0) :
    v ∈ resolventDomain T := by
  rintro ⟨x, _, rfl⟩
  exact hv (Complex.ofReal_im x)

private def realPairing (T : SupportDistribution) (K : Compacts ℝ) : 𝓓_{K}(ℝ, ℝ) →L[ℝ] ℂ :=
  T.comp (TestFunction.ofSupportedInCLM ℝ (subset_univ _))

private theorem complexPairing_ofReal (T : SupportDistribution) (K : Compacts ℝ)
    (φ : 𝓓_{K}(ℝ, ℝ)) :
    supportedComplexPairing T K (ContDiffMapSupportedIn.postcompCLM Complex.ofRealCLM φ) =
      realPairing T K φ := by
  have hRe : supportedProjection Complex.reCLM (ContDiffMapSupportedIn.postcompCLM Complex.ofRealCLM φ) =
      TestFunction.ofSupportedIn (subset_univ _) φ := by
    ext x
    simp [supportedProjection_apply]
  have hIm : supportedProjection Complex.imCLM (ContDiffMapSupportedIn.postcompCLM Complex.ofRealCLM φ) =
      0 := by
    ext x
    simp [supportedProjection_apply]
  rw [supportedComplexPairing_apply, hRe, hIm, map_zero, mul_zero, add_zero]
  rfl

private theorem contDiff_poissonTestFamily (χ φ : SupportTest) {h : ℝ} (hh : 0 < h) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ φ p.1 * χ p.2 * poissonDensity h (p.1 - p.2)) := by
  refine ((φ.contDiff.comp contDiff_fst).mul (χ.contDiff.comp contDiff_snd)).mul ?_
  have hLine : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ p.1 - p.2) :=
    contDiff_fst.sub contDiff_snd
  unfold poissonDensity
  exact contDiff_const.div (contDiff_const.mul ((hLine.pow 2).add contDiff_const))
    fun p ↦ by positivity

private theorem tsupport_poissonTestFamily (χ φ : SupportTest) (h x : ℝ) :
    tsupport (fun y ↦ φ x * χ y * poissonDensity h (x - y)) ⊆ cutoffCompact χ := by
  apply closure_minimal ?_ (isClosed_tsupport χ)
  intro y hy
  apply subset_tsupport
  intro hZero
  exact hy (by simp [hZero])

private theorem boundary_difference_integral (T : SupportDistribution)
    (hT : IsCompact (distributionSupport T))
    (χ φ : SupportTest) {U : Set ℝ} (hU : IsOpen U)
    (hTU : distributionSupport T ⊆ U) (hOne : ∀ x ∈ U, χ x = 1)
    {h : ℝ} (hh : 0 < h) :
    (∫ x : ℝ, (φ x : ℂ) * (cauchyTransform T hT ((x : ℂ) + Complex.I * (h : ℂ)) -
        cauchyTransform T hT ((x : ℂ) - Complex.I * (h : ℂ)))) =
      (-2 * (Real.pi : ℂ) * Complex.I) * realPairing T (cutoffCompact χ) (cutoffPoissonTest χ φ hh) := by
  let K := tsupport φ
  have hK : IsCompact K := φ.hasCompactSupport
  let L := cutoffCompact χ
  let f : ℝ × ℝ → ℝ := fun p ↦ φ p.1 * χ p.2 * poissonDensity h (p.1 - p.2)
  have hf : ContDiff ℝ (⊤ : ℕ∞) f := contDiff_poissonTestFamily χ φ hh
  have hL : ∀ t : ℝ, tsupport (fun x ↦ f (t, x)) ⊆ L := tsupport_poissonTestFamily χ φ h
  let D := realPairing T L
  let A := supportedComplexPairing T L
  let κ : ℂ := -2 * (Real.pi : ℂ) * Complex.I
  let BP (x : ℝ) := cauchyTransform T hT ((x : ℂ) + Complex.I * (h : ℂ))
  let BM (x : ℝ) := cauchyTransform T hT ((x : ℂ) - Complex.I * (h : ℂ))
  have hPoint (x : ℝ) :
      (φ x : ℂ) * (BP x - BM x) = κ * D (supportedRealSlice f hf L hL x) := by
    let p := (x : ℂ) + Complex.I * (h : ℂ)
    let m := (x : ℂ) - Complex.I * (h : ℂ)
    have hp : p.im ≠ 0 := by simp [p, Complex.mul_im, hh.ne']
    have hm : m.im ≠ 0 := by simp [m, Complex.mul_im, hh.ne']
    let hCut (z : ℂ) (hz : z.im ≠ 0) : ResolventCutoff T z :=
      ⟨χ, U, hU, hTU, hOne, fun y _ hy ↦ hz (hy ▸ Complex.ofReal_im y)⟩
    let P := hCut p hp
    let M := hCut m hm
    have hBP : BP x = A (complexResolvent χ p P.misses_pole) := by
      exact (cauchyTransform_eq_pairing T hT (not_on_real_support T hp) P).trans
        (pairing_complexResolvent P).symm
    have hBM : BM x = A (complexResolvent χ m M.misses_pole) := by
      exact (cauchyTransform_eq_pairing T hT (not_on_real_support T hm) M).trans
        (pairing_complexResolvent M).symm
    have hKern :
        (φ x : ℂ) • (complexResolvent χ p P.misses_pole - complexResolvent χ m M.misses_pole) =
          κ • ContDiffMapSupportedIn.postcompCLM Complex.ofRealCLM
            (supportedRealSlice f hf L hL x) := by
      ext y
      change (φ x : ℂ) * ((χ y : ℂ) * (p - (y : ℂ))⁻¹ -
        (χ y : ℂ) * (m - (y : ℂ))⁻¹) = κ * (f (x, y) : ℂ)
      rw [← mul_sub, show (p - (y : ℂ))⁻¹ - (m - (y : ℂ))⁻¹ =
        κ * (poissonDensity h (x - y) : ℂ) from resolvent_jump_eq_poissonDensity hh x y]
      dsimp [f]
      push_cast
      ring
    have h := congrArg A hKern
    rw [hBP, hBM]
    simpa only [A, D, map_smul, map_sub, smul_eq_mul, complexPairing_ofReal] using h
  change (∫ x, (φ x : ℂ) * (BP x - BM x)) = κ * D (cutoffPoissonTest χ φ hh)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := K) (fun x hx ↦ by simp [image_eq_zero_of_notMem_tsupport (f := φ) hx])]
  simp_rw [hPoint]
  rw [integral_const_mul, ← map_supportedRealIntegral f hf hK L hL D]
  congr 2
  ext y
  rw [supportedRealIntegral_apply, cutoffPoissonTest_apply]
  change (∫ x in K, φ x * χ y * poissonDensity h (x - y)) = _
  simp_rw [mul_comm (φ _) (χ y), mul_assoc]
  rw [integral_const_mul]
  congr 1
  have hConv : poissonConvolution h φ y = ∫ x, φ x * poissonDensity h (x - y) := by
    rw [poissonConvolution, convolution_eq_swap]
    apply integral_congr_ae
    exact ae_of_all _ fun x ↦ by
      simp [poissonDensity_sub_symm h x y, mul_comm]
  rw [hConv, setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun x hx ↦ by simp [image_eq_zero_of_notMem_tsupport (f := φ) hx])]

/-- The original distributional jump follows from the normalized real
Poisson approximation in all of the original compact-test seminorms. -/
theorem cauchyTransform_jump (T : SupportDistribution)
    (hT : IsCompact (distributionSupport T)) (φ : SupportTest) :
    Tendsto (fun h : ℝ ↦ ∫ x : ℝ, (φ x : ℂ) *
      (cauchyTransform T hT ((x : ℂ) + Complex.I * (h : ℂ)) -
        cauchyTransform T hT ((x : ℂ) - Complex.I * (h : ℂ))))
      (𝓝[>] 0) (𝓝 (-2 * (Real.pi : ℂ) * Complex.I * T φ)) := by
  obtain ⟨χ, _, U, hU, hTU, hOne⟩ := exists_localized_real_test hT isOpen_univ (subset_univ _)
  let D := realPairing T (cutoffCompact χ)
  have hEq : D (cutoffOriginalTest χ φ) = T φ := by
    apply distribution_eq_of_agrees_near_support T hU hTU
    intro x hx
    change χ x * φ x = φ x
    rw [hOne x hx, one_mul]
  have hTendsto := D.continuous.continuousAt.tendsto.comp (cutoffPoissonTest_tendsto χ φ)
  rw [hEq] at hTendsto
  apply (tendsto_const_nhds.mul hTendsto).congr'
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hh0 : 0 < h := hh
  simp only [Function.comp_apply, dite_eq_left hh0]
  exact (boundary_difference_integral T hT χ φ hU hTU hOne hh0).symm

end WP.V5.Task2.CriticalMoving.CauchyJump
