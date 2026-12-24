import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.LiteralPinchingRowEnvelope
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! The original common physical bands have the local square-integrable
rows needed by both exact cutoffs on the same parameter window. -/

noncomputable section
set_option autoImplicit false

open Set MeasureTheory
open scoped ContDiff

namespace WP.V5.Spectral.SchulzeExact

private theorem exists_local_spectral_box (z₀ : ℂ) (hz₀ : (1 / 2 : ℝ) < z₀.re) :
    ∃ (r R M : ℝ) (V : Set ℂ), 1 / 2 < r ∧ r < 1 ∧ 0 ≤ M ∧ IsOpen V ∧ z₀ ∈ V ∧
      V ⊆ {z : ℂ | (1 / 2 : ℝ) < z.re} ∧ ∀ z ∈ V, r ≤ z.re ∧ z.re ≤ R ∧ ‖z‖ ≤ M := by
  let a := min z₀.re 1
  let r := (1 / 2 + a) / 2
  let R := z₀.re + 1
  let M := ‖z₀‖ + 1
  let V := {z : ℂ | r < z.re} ∩ {z : ℂ | z.re < R} ∩ {z : ℂ | ‖z‖ < M}
  have ha : 1 / 2 < a := lt_min hz₀ (by norm_num)
  have ha₁ : a ≤ 1 := min_le_right _ _
  have hr : 1 / 2 < r := by dsimp only [r]; linarith
  have hra : r < a := by dsimp only [r]; linarith
  refine ⟨r,R,M,V,hr,hra.trans_le ha₁,by positivity,?_,?_,?_,?_⟩
  · exact ((isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)).inter
      (isOpen_lt continuous_norm continuous_const)
  · change (r < z₀.re ∧ z₀.re < R) ∧ ‖z₀‖ < M
    exact ⟨⟨hra.trans_le (min_le_left _ _),lt_add_one _⟩,lt_add_one _⟩
  · exact fun _ hz => hr.trans hz.1.1
  · exact fun _ hz => ⟨hz.1.1.le,hz.1.2.le,hz.2.le⟩

/-- The exact opening end rows admit a common local physical envelope
through zero waist, also covering the ordinary width-one cusp. -/
theorem actual_opening_physical_factor_local_envelope {T : Type*}
    (ell : T → ℝ) (hEll : ∀ t, 0 ≤ ell t ∧ ell t ≤ 1)
    (A A₁ B : ℝ) (hA : 0 < A) (hB : B ≤ A / 2) (hB₁ : B ≤ 1)
    (hSmall : ∀ t, 2 * ell t ≤ A ∧ (ell t) ^ 2 + B ^ 2 ≤ 1) :
    ∀ z₀ ∈ {z : ℂ | (1 / 2 : ℝ) < z.re}, ∃ V : Set ℂ, IsOpen V ∧ z₀ ∈ V ∧
      V ⊆ {z : ℂ | (1 / 2 : ℝ) < z.re} ∧ ∃ W : ℝ → ℝ, MemLp W 2 volume ∧
      ∀ t z, z ∈ V → ∀ a b v w : ℝ, a ∈ Icc A A₁ → b ≤ B →
        ‖pinchingSeparatedGreenRow z (ell t) a b (v-w)‖ +
          ‖pinchingSeparatedNormalRow z (ell t) a b (v-w)‖ ≤ ‖W b‖ := by
  intro z₀ hz₀
  obtain ⟨r,R,M,V,hr,hr₁,hM,hV,hz,hD,hZ⟩ := exists_local_spectral_box z₀ hz₀
  obtain ⟨W,hW,hBound⟩ := actual_pinching_opening_rows_memLp_envelope r R A B M hr hr₁ hA hB hB₁ hM
  refine ⟨V,hV,hz,hD,W,hW,?_⟩
  intro t z hz a b v w ha hb
  obtain ⟨hRe,hRe',hNorm⟩ := hZ z hz
  refine hBound z (ell t) a b (v-w) hRe hRe' hNorm (hEll t).1 (hEll t).2 (hSmall t).1 ha.1 hb ?_
  rcases le_or_gt b 0 with h | h
  · exact Or.inr h
  · left
    have hSq : b ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ h.le hb _
    exact (Real.sqrt_le_iff).mpr ⟨zero_le_one,by nlinarith only [hSq,(hSmall t).2]⟩

/-- On a full positive waist window, the exact signed row envelopes
obey the same local spectral family specification. -/
theorem actual_positive_physical_factor_local_envelope {T : Type*}
    (ell : T → ℝ) (δ L A A₁ B : ℝ) (hδ : 0 < δ) (hδL : δ ≤ L)
    (hEll : ∀ t, δ ≤ ell t ∧ ell t ≤ L)
    (hA : 0 < A) (hAA : A ≤ A₁) (hB : 0 ≤ B) (hBA : B < A) :
    ∀ z₀ ∈ {z : ℂ | (1 / 2 : ℝ) < z.re}, ∃ V : Set ℂ, IsOpen V ∧ z₀ ∈ V ∧
      V ⊆ {z : ℂ | (1 / 2 : ℝ) < z.re} ∧ ∃ W : ℝ → ℝ, MemLp W 2 volume ∧
      ∀ t z, z ∈ V → ∀ a b v w : ℝ, a ∈ Icc A A₁ → b ≤ B →
        ‖pinchingSeparatedGreenRow z (ell t) a b (v-w)‖ +
          ‖pinchingSeparatedNormalRow z (ell t) a b (v-w)‖ ≤ ‖W b‖ := by
  intro z₀ hz₀
  obtain ⟨r,R,M,V,hr,_,hM,hV,hz,hD,hZ⟩ := exists_local_spectral_box z₀ hz₀
  obtain ⟨W,hW,hBound⟩ := actual_positive_pinching_rows_memLp_envelope δ L A A₁ B r R M
    hδ hδL hA hAA hB hBA hr hM
  refine ⟨V,hV,hz,hD,W,hW,?_⟩
  intro t z hz a b v w ha hb
  obtain ⟨hRe,hRe',hNorm⟩ := hZ z hz
  exact hBound z (ell t) a b (v-w) hRe hRe' hNorm (hEll t).1 (hEll t).2 ha.1 ha.2 hb

/-- The first and second derivatives of a genuine smooth radial cutoff
have the common coefficient bound on every compact physical band. -/
theorem physical_radial_cutoff_compact_coefficient_bound {T : Type*} [TopologicalSpace T]
    [CompactSpace T] (ell : T → ℝ) (hEll : Continuous ell) (A A₁ B : ℝ)
    (J κ : ℝ → ℝ) (hJ : ∀ b, ‖J b‖ ≤ 1) (hκ : ContDiff ℝ ∞ κ) :
    ∃ C ≥ (0 : ℝ), ∀ (t : T) (a b : ℝ), a ∈ Icc A A₁ → b ≤ B →
      ‖J b‖ * (‖2*a*deriv κ a+((ell t)^2+a^2)*deriv (deriv κ) a‖ +
        2*‖((ell t)^2+a^2)*deriv κ a‖) ≤ C := by
  let f (p : T × ℝ) :=
    ‖2*p.2*deriv κ p.2+((ell p.1)^2+p.2^2)*deriv (deriv κ) p.2‖ +
      2*‖((ell p.1)^2+p.2^2)*deriv κ p.2‖
  have hD : ContDiff ℝ ∞ (deriv κ) := (contDiff_infty_iff_deriv.mp hκ).2
  have hDD : ContDiff ℝ ∞ (deriv (deriv κ)) := (contDiff_infty_iff_deriv.mp hD).2
  have hA₀ : Continuous (fun p : T × ℝ => deriv κ p.2) := hD.continuous.comp continuous_snd
  have hA₁ : Continuous (fun p : T × ℝ => deriv (deriv κ) p.2) :=
    hDD.continuous.comp continuous_snd
  have hWeight : Continuous (fun p : T × ℝ => (ell p.1)^2 + p.2^2) :=
    ((hEll.comp continuous_fst).pow 2).add (continuous_snd.pow 2)
  have hF : Continuous f :=
    ((((continuous_const.mul continuous_snd).mul hA₀).add (hWeight.mul hA₁)).norm).add
      (continuous_const.mul ((hWeight.mul hA₀).norm))
  have hCompact : IsCompact ((univ : Set T) ×ˢ Icc A A₁) := isCompact_univ.prod isCompact_Icc
  obtain ⟨C,hC⟩ := hCompact.exists_bound_of_continuousOn hF.continuousOn
  refine ⟨max 0 C,le_max_left _ _,?_⟩
  intro t a b ha _
  have hF₀ : 0 ≤ f (t,a) := by dsimp only [f]; positivity
  change ‖J b‖ * f (t,a) ≤ _
  calc
    _ ≤ 1 * f (t,a) := mul_le_mul_of_nonneg_right (hJ b) hF₀
    _ ≤ _ := by
      rw [one_mul,← Real.norm_of_nonneg hF₀]
      exact (hC (t,a) ⟨mem_univ _,ha⟩).trans (le_max_right _ _)

end WP.V5.Spectral.SchulzeExact
