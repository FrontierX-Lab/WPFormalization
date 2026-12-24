import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualRecessiveAngularColumn

/-! Polynomial control of the recessive original column along a curve whose
limiting direction lies inside the original normalization cone. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.Analysis.PainleveSpectralConeActual

open Complex Filter Set Matrix PainleveInfinityActual PainleveKapaevActual
open PainleveSpectralActual PainleveVerticalActual
open scoped Topology Matrix.Norms.Elementwise

private theorem conePhase_real_tendsto {e : ℝ → ℂ} {θ : ℝ → ℝ} {θ₀ : ℝ}
    (hE : Tendsto e atTop (𝓝 0)) (hθ : Tendsto θ atTop (𝓝 θ₀)) :
    Tendsto (fun t => (conePhase (e t) (θ t)).re) atTop (𝓝 ((conePhase 0 θ₀).re)) := by
  let c (v : ℝ) := (4/5 : ℝ) * Real.cos (5*v/2)
  have hC : Continuous c := by dsimp [c]; fun_prop
  have h₀ : Tendsto (fun t => c (θ t)) atTop (𝓝 (c θ₀)) := (hC.tendsto θ₀).comp hθ
  have hBounds (t : ℝ) : ‖(e t * coneRootUnit (θ t)).re‖ ≤ ‖e t‖ := by
    rw [Real.norm_eq_abs]
    have h := Complex.abs_re_le_norm (e t * coneRootUnit (θ t))
    rwa [norm_mul,coneRootUnit_norm,mul_one] at h
  have hNorm : Tendsto (fun t => ‖e t‖) atTop (𝓝 0) := by simpa only [norm_zero] using hE.norm
  have h₁ := squeeze_zero_norm hBounds hNorm
  rw [conePhase_zero_re]
  have hSum : Tendsto (fun t => c (θ t) + (e t * coneRootUnit (θ t)).re) atTop (𝓝 (c θ₀)) := by
    simpa only [add_zero] using h₀.add h₁
  refine hSum.congr fun t => ?_
  have ht := conePhase_zero_re (θ t)
  change (conePhase 0 (θ t)).re = c (θ t) at ht
  rw [←ht]
  simp [conePhase,Complex.add_re]

set_option maxHeartbeats 1300000 in
-- The original first-precision normalization and both literal phase columns are elaborated here.
/-- The sign of the limiting phase picks the recessive original column along
any unbounded curve staying inside the upper normalization cone. -/
theorem original_upper_recessive_column_exponential_bound (k : ℤ) {x : ℂ}
    (hx : x ∈ actualKapaevRegularSet k) (Z : ℝ → ℂ) {φ₀ : ℝ}
    (hφ₀ : 0 < φ₀) (hφ₀' : φ₀ < 2 * Real.pi / 5)
    (hZ : Tendsto (fun t => ‖Z t‖) atTop atTop)
    (hφ : Tendsto (fun t => (Z t).arg) atTop (𝓝 φ₀))
    (first : Bool) (hPhase : if first then (conePhase 0 φ₀).re < 0 else 0 < (conePhase 0 φ₀).re) :
    ∃ C d : ℝ, 0 ≤ C ∧ 0 < d ∧ ∀ᶠ t : ℝ in atTop,
      ‖actualEntireMatrix k x (Z t) * (if first then firstSpectralColumn else secondSpectralColumn)‖ ≤
        C * ‖Z t‖ * Real.exp (-d * (Real.sqrt ‖Z t‖) ^ 5) := by
  let δ := min (φ₀ / 2) ((2 * Real.pi / 5 - φ₀) / 2)
  have hδ : 0 < δ := lt_min (half_pos hφ₀) (half_pos (sub_pos.mpr hφ₀'))
  have hδ₁ : δ ≤ φ₀ / 2 := min_le_left _ _
  have hδ₂ : δ ≤ (2 * Real.pi / 5 - φ₀) / 2 := min_le_right _ _
  have hδπ : δ < Real.pi / 5 := by linarith
  have hConeNear : ∀ᶠ t in atTop, (Z t).arg ∈ Icc δ (2 * Real.pi / 5 - δ) := by
    have h := hφ.eventually (Ioo_mem_nhds (show δ < φ₀ by linarith)
      (show φ₀ < 2 * Real.pi / 5 - δ by linarith))
    exact h.mono fun _ ht => Ioo_subset_Icc_self ht
  obtain ⟨A,T,hA,_,hEstimate⟩ := actual_spectral_closed_cone_first_precision k hx hδ hδπ
  let r (t : ℝ) := Real.sqrt ‖Z t‖
  let e (t : ℝ) := x / (r t : ℂ)^4
  let P (t : ℝ) := conePhase (e t) (Z t).arg
  have hR : Tendsto r atTop atTop := Real.tendsto_sqrt_atTop.comp hZ
  have hE : Tendsto e atTop (𝓝 0) := (cone_parameter_tendsto x).comp hR
  have hP : Tendsto (fun t => (P t).re) atTop (𝓝 ((conePhase 0 φ₀).re)) :=
    conePhase_real_tendsto hE hφ
  let d := |(conePhase 0 φ₀).re| / 2
  have hd : 0 < d := by
    have hNe : (conePhase 0 φ₀).re ≠ 0 := by
      cases first
      · exact (show 0 < (conePhase 0 φ₀).re from hPhase).ne'
      · exact (show (conePhase 0 φ₀).re < 0 from hPhase).ne
    exact half_pos (abs_pos.mpr hNe)
  have hPhaseNear : ∀ᶠ t : ℝ in atTop, if first then (P t).re ≤ -d else d ≤ (P t).re := by
    cases first
    · have hPos : 0 < (conePhase 0 φ₀).re := hPhase
      have hLt : d < (conePhase 0 φ₀).re := by
        dsimp only [d]
        rw [abs_of_pos hPos]
        exact half_lt_self hPos
      exact (hP.eventually_const_lt hLt).mono fun _ ht => ht.le
    · have hNeg : (conePhase 0 φ₀).re < 0 := hPhase
      have hLt : (conePhase 0 φ₀).re < -d := by
        dsimp only [d]
        rw [abs_of_neg hNeg]
        linarith
      exact (hP.eventually_lt_const hLt).mono fun _ ht => ht.le
  let M := A + ‖(1 : Mat2)‖ + ‖actualKapaevH k x • sigma3‖
  refine ⟨32 * ‖infinityUnit‖ * M, d, by positivity, hd, ?_⟩
  filter_upwards [hConeNear,hZ.eventually (eventually_ge_atTop (max T 1)),hPhaseNear] with t hAngle hLarge hSign
  let z := Z t
  let t₀ := r t
  let φ := z.arg
  have hRZ : t₀ ^ 2 = ‖z‖ := Real.sq_sqrt (norm_nonneg _)
  have hR₁ : 1 ≤ t₀ := Real.one_le_sqrt.mpr ((le_max_right _ _).trans hLarge)
  have hAt : 1 ≤ ‖z‖ := (le_max_right _ _).trans hLarge
  have hRt : 0 < t₀ := zero_lt_one.trans_le hR₁
  have hZeq : spectralConeRay ‖z‖ φ = z := by
    rw [spectralConeRay,mul_comm I,Complex.norm_mul_exp_arg_mul_I]
  have hAbs : |φ| < 2 * Real.pi / 5 := by
    change φ ∈ Icc δ (2 * Real.pi / 5 - δ) at hAngle
    rw [abs_of_pos (hδ.trans_le hAngle.1)]
    linarith [hAngle.2]
  have hPw : (infinityTheta x z).re = t₀^5*(P t).re := by
    have h := cone_square_theta x hRt hAbs
    rw [spectralConeRay_square,hRZ,hZeq] at h
    rw [h, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hBounds := (hEstimate ‖z‖ ((le_max_left _ _).trans hLarge) φ hAngle).1
  rw [hZeq] at hBounds
  let N := branchGaugeInv z * actualEntireMatrix k x z * phaseDiagonal (-infinityTheta x z)
  let J := (1 : Mat2) - (branchRoot z)⁻¹ • (actualKapaevH k x • sigma3)
  have hRoot : ‖branchRoot z‖ = t₀ := by
    have h := congrArg norm (branchRoot_sq z)
    rw [norm_pow,←hRZ] at h
    nlinarith [norm_nonneg (branchRoot z)]
  have hN : ‖N‖ ≤ M := by
    calc
      _ ≤ ‖N-J‖+‖J‖ := by simpa using norm_add_le (N-J) J
      _ ≤ A * ‖z‖ ^ (-1 : ℝ) + (‖(1 : Mat2)‖ + ‖(branchRoot z)⁻¹‖ * ‖actualKapaevH k x • sigma3‖) := by
        refine add_le_add hBounds ?_
        simpa only [J,norm_smul] using norm_sub_le (1 : Mat2) ((branchRoot z)⁻¹ • (actualKapaevH k x • sigma3))
      _ ≤ M := by
        rw [Real.rpow_neg (norm_nonneg z),Real.rpow_one,norm_inv,hRoot]
        have h₁ := mul_le_of_le_one_right hA.le (inv_le_one_of_one_le₀ hAt)
        have h₂ := mul_le_of_le_one_left (norm_nonneg (actualKapaevH k x • sigma3)) (inv_le_one_of_one_le₀ hR₁)
        dsimp [M]
        linarith
  let E := if first then firstSpectralColumn else secondSpectralColumn
  have hColumn : ‖angularBalance t₀ * actualEntireMatrix k x z * E‖ ≤
      (16 * ‖infinityUnit‖ * M) * t₀ ^ 2 * Real.exp (-d * t₀ ^ 5) := by
    have hRnorm : ‖z‖ = t₀ ^ 2 := hRZ.symm
    cases first
    · have h := norm_original_second_column_of_normalization hR₁ hRnorm hN
      have hs := mul_le_mul_of_nonneg_left (show d ≤ (P t).re from hSign)
        (pow_nonneg hRt.le 5)
      refine h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
      rw [hPw]
      linarith only [hs]
    · have h := norm_original_first_column_of_normalization hR₁ hRnorm hN
      have hs := mul_le_mul_of_nonneg_left (show (P t).re ≤ -d from hSign)
        (pow_nonneg hRt.le 5)
      refine h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
      rw [hPw]
      linarith only [hs]
  calc
    _ ≤ 2 * ‖angularBalance t₀ * actualEntireMatrix k x z * E‖ :=
      norm_unbalanced_spectral_projection hR₁ _ _
    _ ≤ 2 * ((16 * ‖infinityUnit‖ * M) * t₀ ^ 2 * Real.exp (-d * t₀ ^ 5)) := by gcongr
    _ = _ := by rw [hRZ]; dsimp only [t₀, r, z]; ring

/-- The polynomial bound used for raw half-phase integrability. -/
theorem original_upper_recessive_column_poly_bound (k : ℤ) {x : ℂ}
    (hx : x ∈ actualKapaevRegularSet k) (Z : ℝ → ℂ) {φ₀ : ℝ}
    (hφ₀ : 0 < φ₀) (hφ₀' : φ₀ < 2 * Real.pi / 5)
    (hZ : Tendsto (fun t => ‖Z t‖) atTop atTop)
    (hφ : Tendsto (fun t => (Z t).arg) atTop (𝓝 φ₀))
    (first : Bool) (hPhase : if first then (conePhase 0 φ₀).re < 0 else 0 < (conePhase 0 φ₀).re) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t : ℝ in atTop,
      ‖actualEntireMatrix k x (Z t) * (if first then firstSpectralColumn else secondSpectralColumn)‖ ≤
        C * ‖Z t‖ := by
  obtain ⟨C, d, hC, hd, hB⟩ := original_upper_recessive_column_exponential_bound k hx Z
    hφ₀ hφ₀' hZ hφ first hPhase
  refine ⟨C, hC, hB.mono fun t ht => ht.trans ?_⟩
  apply mul_le_of_le_one_right (by positivity)
  exact Real.exp_le_one_iff.mpr (by
    rw [neg_mul]
    exact neg_nonpos.mpr (mul_nonneg hd.le (by positivity)))


end WP.Analysis.PainleveSpectralConeActual
