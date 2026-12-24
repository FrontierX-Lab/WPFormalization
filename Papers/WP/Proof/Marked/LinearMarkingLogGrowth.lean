import Papers.WP.Proof.Marked.AllMarkingGammaEnvelope
import Papers.WP.Proof.Marked.MacroscopicSeparating

/-! The original marked amplitudes have arbitrarily small logarithmic
error in a sufficiently small LINEAR marking window. The proof uses the
new exact all-marking envelope, original fixed-one-marking growth, and
the original cusp inequality. No growing-marking asymptotic is assumed. -/
noncomputable section
namespace WP
open Set

lemma A_log_uniform_absolute :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ Y ∈ Icc (0 : ℝ) y₀, |Real.log (A Y)| ≤ B := by
  have hc : Continuous (fun Y : Icc (0 : ℝ) y₀ => Real.log (A (Y : ℝ))) := by
    exact (continuousOn_iff_continuous_domRestrict.mp
      Analysis.A_continuousOn_closed_parameter).log
        (fun Y => (Analysis.marked_A_pos Y Y.property).ne')
  obtain ⟨B, hB⟩ := isCompact_univ.bddAbove_image hc.norm.continuousOn
  refine ⟨max 0 B, le_max_left _ _, ?_⟩
  intro Y hY
  have he : |Real.log (A Y)| ≤ B := by
    simpa only [Real.norm_eq_abs] using hB
      (mem_image_of_mem _ (mem_univ (⟨Y, hY⟩ : Icc (0 : ℝ) y₀)))
  exact he.trans (le_max_right _ _)

/-- Each ACTUAL cusp insertion loses at most one constant in the Gamma/A
logarithmic normalization. The exact Gamma recursion cancels its h factor. -/
lemma markedLogError_cusp_lower :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ P : PsiTheory, ∀ g p : ℕ,
      1 ≤ p → Stable g p → ∀ Y ∈ Icc (0 : ℝ) y₀,
      markedLogError P g p Y - K ≤ markedLogError P g (p + 1) Y := by
  obtain ⟨C, hC, hstep⟩ := W_cusp_uniform_bound
  obtain ⟨B, hB, hA⟩ := A_log_uniform_absolute
  refine ⟨B + |Real.log C|, by positivity, ?_⟩
  intro P g p hp hs Y hY
  have hh : 0 < (complexity g p : ℝ) := by
    exact_mod_cast (show 0 < complexity g p by unfold Stable complexity at *; omega)
  have hW := W_pos P g p hp hs Y hY
  have hW' := W_pos P g (p + 1) (by omega) (by unfold Stable at *; omega) Y hY
  have hΓ := Real.Gamma_pos_of_pos hh
  have hl := Real.log_le_log (mul_pos hh hW) (hstep P g p hs Y hY)
  rw [Real.log_mul hh.ne' hW.ne', Real.log_mul hC.ne' hW'.ne'] at hl
  have hcomp : complexity g (p + 1) = complexity g p + 1 := by
    unfold Stable complexity at *
    omega
  have hgam : Real.log (Real.Gamma (complexity g (p + 1) : ℝ)) =
      Real.log (complexity g p : ℝ) + Real.log (Real.Gamma (complexity g p : ℝ)) := by
    rw [hcomp, Nat.cast_add, Nat.cast_one, Real.Gamma_add_one hh.ne',
      Real.log_mul hh.ne' hΓ.ne']
  have ha := (abs_le.mp (hA Y hY)).1
  unfold markedLogError
  rw [hgam, hcomp, Nat.cast_add, Nat.cast_one]
  linarith [le_abs_self (Real.log C)]

lemma markedLogError_marking_lower :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ P : PsiTheory, ∀ g p : ℕ,
      1 ≤ g → 1 ≤ p → ∀ Y ∈ Icc (0 : ℝ) y₀,
      markedLogError P g 1 Y - K * (p - 1 : ℕ) ≤ markedLogError P g p Y := by
  obtain ⟨K, hK, hstep⟩ := markedLogError_cusp_lower
  refine ⟨K, hK, ?_⟩
  intro P g p hg hp Y hY
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hp
  induction n with
  | zero => simp
  | succ n ih =>
    have ih := ih (by omega)
    have hs := hstep P g (1 + n) (by omega) (by unfold Stable; omega) Y hY
    simp only [Nat.add_sub_cancel_left, Nat.cast_add, Nat.cast_one] at ih ⊢
    have he : 1 + (n + 1) = (1 + n) + 1 := by omega
    rw [he]
    linarith

/-- Uniform upper logarithmic error for ALL positive markings; the true
h^{-1/2} factor is retained in the source envelope and only bounded by one here. -/
lemma markedLogError_uniform_upper (P : PsiTheory) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ g p : ℕ, 1 ≤ p → Stable g p →
      ∀ Y ∈ Icc (0 : ℝ) y₀, markedLogError P g p Y ≤ B := by
  obtain ⟨C, hC, hbound⟩ := W_all_marking_gamma_envelope P
  refine ⟨|Real.log C|, abs_nonneg _, ?_⟩
  intro g p hp hs Y hY
  have hh1 : (1 : ℝ) ≤ complexity g p := by
    exact_mod_cast (show 1 ≤ complexity g p by unfold Stable complexity at *; omega)
  have hh : 0 < (complexity g p : ℝ) := by linarith
  have hΓ := Real.Gamma_pos_of_pos hh
  have hA := Analysis.marked_A_pos Y hY
  have hW := W_pos P g p hp hs Y hY
  have hroot := Real.one_le_sqrt.mpr hh1
  have hb : W P g p Y ≤ C * Real.Gamma (complexity g p : ℝ) *
      (A Y)⁻¹ ^ complexity g p :=
    (hbound g p hp hs Y hY).trans (div_le_self (by positivity) hroot)
  have hl := Real.log_le_log hW hb
  rw [Real.log_mul (mul_pos hC hΓ).ne' (by positivity),
    Real.log_mul hC.ne' hΓ.ne', Real.log_pow, Real.log_inv] at hl
  unfold markedLogError
  linarith [le_abs_self (Real.log C)]

/-- This is the genuinely enlarged LINEAR range; eta depends on epsilon,
while the constants precede every genus, marking count and real parameter. -/
theorem W_linear_markings_log_small (P : PsiTheory) (ε : ℝ) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ η < 1 ∧ ∃ G : ℕ, ∀ g ≥ G, ∀ p : ℕ,
      1 ≤ p → (p : ℝ) ≤ η * (complexity g p : ℝ) →
      ∀ Y ∈ Icc (0 : ℝ) y₀, |markedLogError P g p Y| ≤ ε * (g : ℝ) := by
  obtain ⟨K, hK, hlower⟩ := markedLogError_marking_lower
  obtain ⟨B, hB, hupper⟩ := markedLogError_uniform_upper P
  obtain ⟨G₀, hbase⟩ := W_uniform_log_growth P 1 (by norm_num) (ε / 2) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_ge (2 * B / ε)
  let η : ℝ := min (1 / 4) (ε / (8 * (K + 1)))
  have hη : 0 < η := by dsimp [η]; positivity
  have hηquarter : η ≤ 1 / 4 := min_le_left _ _
  have hηK : 8 * K * η ≤ ε := by
    have he := (le_div_iff₀ (show 0 < 8 * (K + 1) by positivity)).mp (min_le_right (1 / 4) (ε / (8
        * (K + 1))))
    have hkη := mul_nonneg hK hη.le
    nlinarith
  refine ⟨η, hη, by linarith, max 2 (max G₀ N), ?_⟩
  intro g hg p hp hpη Y hY
  have hg2 : 2 ≤ g := (le_max_left _ _).trans hg
  have hgG : G₀ ≤ g := (le_max_left _ _).trans ((le_max_right _ _).trans hg)
  have hgN : N ≤ g := (le_max_right _ _).trans ((le_max_right _ _).trans hg)
  have hs : Stable g p := by unfold Stable; omega
  have hcomp : (complexity g p : ℝ) = 2 * (g : ℝ) + p - 2 := by
    unfold complexity
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have hcomp4 : (complexity g p : ℝ) ≤ 4 * g := by
    have hh0 : (0 : ℝ) ≤ complexity g p := Nat.cast_nonneg _
    have he := mul_le_mul_of_nonneg_right hηquarter hh0
    nlinarith only [hpη, hcomp, he]
  have hpcap : K * (p : ℝ) ≤ ε / 2 * (g : ℝ) := by
    have he := mul_le_mul_of_nonneg_left
      (hpη.trans (mul_le_mul_of_nonneg_left hcomp4 hη.le)) hK
    have he' := mul_le_mul_of_nonneg_right hηK (Nat.cast_nonneg g)
    nlinarith only [he, he']
  have hlo := hlower P g p (by omega) hp Y hY
  have hb := (abs_le.mp (hbase g hgG Y hY)).1
  change -(ε / 2 * (g : ℝ)) ≤ markedLogError P g 1 Y at hb
  have hpminus : ((p - 1 : ℕ) : ℝ) ≤ p := by exact_mod_cast Nat.sub_le p 1
  have hkminus := mul_le_mul_of_nonneg_left hpminus hK
  have hBg : B ≤ ε * (g : ℝ) := by
    have he := (div_le_iff₀ hε).mp (hN.trans (show (N : ℝ) ≤ g by exact_mod_cast hgN))
    linarith
  exact abs_le.mpr ⟨by change -(ε * (g : ℝ)) ≤ _; linarith,
    (hupper g p hp hs Y hY).trans hBg⟩

end WP
