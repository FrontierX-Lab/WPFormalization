import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.LiteralPinchingRowEnvelope
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.PhysicalEndPartitionCutoff

/-! True physical transition cutoffs share the exact bounds required by
the common signed measured end, both through the opening and away from it. -/

noncomputable section
set_option autoImplicit false

open Filter Set MeasureTheory
open scoped Topology ContDiff

namespace WP.V5.Spectral.SchulzeExact

private theorem exists_spectral_right_window (z₀ : ℂ) (hz₀ : 1/2 < z₀.re) :
    ∃ r R M : ℝ, 1/2 < r ∧ r < 1 ∧ 0 ≤ M ∧ ∃ V : Set ℂ, IsOpen V ∧ z₀ ∈ V ∧
      V ⊆ {z : ℂ | 1/2 < z.re} ∧ ∀ z ∈ V, r ≤ z.re ∧ z.re ≤ R ∧ ‖z‖ ≤ M := by
  let r := min (3/4 : ℝ) ((z₀.re+1/2)/2)
  let R := ‖z₀‖+1
  let V := {z : ℂ | r < z.re} ∩ {z : ℂ | ‖z‖ < R}
  have hr : 1/2 < r := lt_min (by norm_num) (by linarith)
  have hr₁ : r < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hz : z₀ ∈ V := by
    refine ⟨?_,by change ‖z₀‖ < ‖z₀‖ + 1; linarith⟩
    change min (3 / 4 : ℝ) ((z₀.re + 1 / 2) / 2) < z₀.re
    exact (min_le_right _ _).trans_lt (by linarith only [hz₀])
  refine ⟨r,R,R,hr,hr₁,by dsimp [R]; positivity,V,?_,hz,?_,?_⟩
  · exact (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt continuous_norm continuous_const)
  · intro w hw
    exact hr.trans hw.1
  · intro w hw
    exact ⟨hw.1.le,(Complex.re_le_norm w).trans hw.2.le,hw.2.le⟩

/-- For the genuine near-zero range a single square-integrable radial
envelope works on each local half-plane neighborhood. -/
theorem actual_opening_end_kernel_local_bounds {T : Type*} (ell : T → ℝ)
    (A B : ℝ) (hA : 0 < A) (hB : B ≤ A/2) (hB₁ : B ≤ 1/2)
    (he : ∀ t, 0 ≤ ell t) (he₁ : ∀ t, ell t ≤ 1/2) (heA : ∀ t, 2*ell t ≤ A) :
    ∀ z₀ ∈ {z : ℂ | 1/2 < z.re}, ∃ V : Set ℂ, IsOpen V ∧ z₀ ∈ V ∧
      V ⊆ {z : ℂ | 1/2 < z.re} ∧ ∃ W : ℝ → ℝ, MemLp W 2 volume ∧
      ∀ (p : T) (z : ℂ), z ∈ V → ∀ a b t v : ℝ, A ≤ a → b ≤ B →
        ‖pinchingSeparatedGreenRow z (ell p) a b (t-v)‖ +
          ‖pinchingSeparatedNormalRow z (ell p) a b (t-v)‖ ≤ ‖W b‖ := by
  intro z₀ hz₀
  obtain ⟨r,R,M,hr,hr₁,hM,V,hV,hzV,hVD,hRead⟩ := exists_spectral_right_window z₀ hz₀
  obtain ⟨W,hW,hBound⟩ := actual_pinching_opening_rows_memLp_envelope r R A B M
    hr hr₁ hA hB (hB₁.trans (by norm_num)) hM
  refine ⟨V,hV,hzV,hVD,W,hW,?_⟩
  intro p z hz a b t v ha hb
  obtain ⟨hz₁,hz₂,hz₃⟩ := hRead z hz
  apply hBound z (ell p) a b (t-v) hz₁ hz₂ hz₃ (he p) ((he₁ p).trans (by norm_num)) (heA p) ha hb
  by_cases h : b ≤ 0
  · exact Or.inr h
  · refine Or.inl ((Real.sqrt_le_iff).mpr ⟨by norm_num,?_⟩)
    have hBe : b ≤ 1/2 := hb.trans hB₁
    have hB₀ : 0 ≤ b := le_of_lt (lt_of_not_ge h)
    nlinarith only [sq_nonneg (ell p),sq_nonneg b,
      mul_nonneg (he p) (sub_nonneg.mpr (he₁ p)),mul_nonneg hB₀ (sub_nonneg.mpr hBe),
      he₁ p,hBe]

/-- Every compact positive waist range has its exact full signed
cylinder envelope, with the actual strict radial gap. -/
theorem actual_positive_end_kernel_local_bounds {T : Type*} (ell : T → ℝ)
    (δ L A A₁ B : ℝ) (hδ : 0 < δ) (hδL : δ ≤ L) (hA : 0 < A)
    (hAA : A ≤ A₁) (hB : 0 ≤ B) (hBA : B < A)
    (heδ : ∀ t, δ ≤ ell t) (heL : ∀ t, ell t ≤ L) :
    ∀ z₀ ∈ {z : ℂ | 1/2 < z.re}, ∃ V : Set ℂ, IsOpen V ∧ z₀ ∈ V ∧
      V ⊆ {z : ℂ | 1/2 < z.re} ∧ ∃ W : ℝ → ℝ, MemLp W 2 volume ∧
      ∀ (p : T) (z : ℂ), z ∈ V → ∀ a b t v : ℝ, a ∈ Icc A A₁ → b ≤ B →
        ‖pinchingSeparatedGreenRow z (ell p) a b (t-v)‖ +
          ‖pinchingSeparatedNormalRow z (ell p) a b (t-v)‖ ≤ ‖W b‖ := by
  intro z₀ hz₀
  obtain ⟨r,R,M,hr,_,hM,V,hV,hzV,hVD,hRead⟩ := exists_spectral_right_window z₀ hz₀
  obtain ⟨W,hW,hBound⟩ := actual_positive_pinching_rows_memLp_envelope δ L A A₁ B r R M
    hδ hδL hA hAA hB hBA hr hM
  refine ⟨V,hV,hzV,hVD,W,hW,?_⟩
  intro p z hz a b t v ha hb
  obtain ⟨hz₁,hz₂,hz₃⟩ := hRead z hz
  exact hBound z (ell p) a b (t-v) hz₁ hz₂ hz₃ (heδ p) (heL p) ha.1 ha.2 hb

/-- The actual two derivative multipliers are bounded on one genuinely
compact transition band for all waist lengths in the chosen window. -/
theorem exists_actual_end_kernel_cutoff_bound {T : Type*} (ell : T → ℝ)
    (L A A₁ : ℝ) (he : ∀ t, ell t ∈ Icc 0 L)
    (J κ₁ κ₂ : ℝ → ℝ) (hJ : ∀ r, ‖J r‖ ≤ 1)
    (hκ₁ : ContinuousOn κ₁ (Icc A A₁)) (hκ₂ : ContinuousOn κ₂ (Icc A A₁)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : T) (a b : ℝ), a ∈ Icc A A₁ →
      ‖J b‖*(‖2*a*κ₁ a+((ell p)^2+a^2)*κ₂ a‖ + 2*‖((ell p)^2+a^2)*κ₁ a‖) ≤ C := by
  let Q := Icc (0 : ℝ) L ×ˢ Icc A A₁
  let F (x : ℝ × ℝ) := ‖2*x.2*κ₁ x.2+(x.1^2+x.2^2)*κ₂ x.2‖ +
    2*‖(x.1^2+x.2^2)*κ₁ x.2‖
  have hQ : IsCompact Q := isCompact_Icc.prod isCompact_Icc
  have h1 : ContinuousOn (fun x : ℝ × ℝ => κ₁ x.2) Q :=
    hκ₁.comp continuous_snd.continuousOn (fun _ hx => hx.2)
  have h2 : ContinuousOn (fun x : ℝ × ℝ => κ₂ x.2) Q :=
    hκ₂.comp continuous_snd.continuousOn (fun _ hx => hx.2)
  have hℓ : Continuous (fun x : ℝ × ℝ => x.1^2+x.2^2) :=
    (continuous_fst.pow 2).add (continuous_snd.pow 2)
  have hC : ContinuousOn F Q := by
    change ContinuousOn (fun x : ℝ × ℝ =>
      ‖2*x.2*κ₁ x.2+(x.1^2+x.2^2)*κ₂ x.2‖ + 2*‖(x.1^2+x.2^2)*κ₁ x.2‖) Q
    exact ((((continuous_const.mul continuous_snd).continuousOn.mul h1).add
      (hℓ.continuousOn.mul h2)).norm).add ((hℓ.continuousOn.mul h1).norm.const_mul _)
  obtain ⟨C,hBound⟩ := (hQ.image_of_continuousOn hC).bddAbove
  refine ⟨max 0 C,le_max_left _ _,?_⟩
  intro p a b ha
  have hF : 0 ≤ F (ell p,a) := by unfold F; positivity
  have hDom := hBound ⟨(ell p,a),⟨he p,ha⟩,rfl⟩
  exact ((mul_le_mul_of_nonneg_right (hJ b) hF).trans_eq (one_mul _)).trans
    (hDom.trans (le_max_right _ _))

end WP.V5.Spectral.SchulzeExact
