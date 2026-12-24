import Papers.WP.Proof.Tight.SeparatingScale
import Papers.WP.Proof.Marked.UniformCorrectionBounds
import Papers.WP.Proof.Marked.IteratedRatios

/-!
v5 appC1, the all-marking envelope in equation (gevrey-envelope).
Only the ORIGINAL W and ORIGINAL A are used. Fixed-marking leading
prefactors and finite-genus compactness are reused from the existing
proved prefactor comparison; closed-endpoint passage is proved below.
Genus exchange has constant ONE, and the one-marking genus ratio is used
only once for odd marking counts. No growing-marking expansion is assumed.
-/

noncomputable section
namespace WP

open Set Filter
open scoped Topology

/-- The exact Gamma/A scale, including the square-root loss needed for
macroscopic entropy and graph-allocation estimates. -/
def WGammaScale (h : ℕ) (Y : ℝ) : ℝ :=
  Real.Gamma (h : ℝ) * (A Y)⁻¹ ^ h / Real.sqrt (h : ℝ)

theorem WGammaScale_pos (h : ℕ) (hh : 1 ≤ h)
    (Y : ℝ) (hY : Y ∈ Icc (0 : ℝ) y₀) : 0 < WGammaScale h Y := by
  have hhR : 0 < (h : ℝ) := by exact_mod_cast (show 0 < h by omega)
  unfold WGammaScale
  exact div_pos (mul_pos (Real.Gamma_pos_of_pos hhR)
    (pow_pos (inv_pos.mpr (Analysis.marked_A_pos Y hY)) _))
      (Real.sqrt_pos.mpr hhR)

/-- Exact normalization, retaining A^{-h} and h^{-1/2}. -/
theorem normalizedMarkedModel_gamma_scale (g p : ℕ) (hs : Stable g p)
    (Y : ℝ) (hY : Y ∈ Icc (0 : ℝ) y₀) :
    (4 : ℝ) ^ g * normalizedMarkedModel g p Y =
      WGammaScale (complexity g p) Y *
        (Real.sqrt (A Y * Theta Y) / Real.sqrt Real.pi) := by
  have hhR : 0 < (complexity g p : ℝ) := by
    exact_mod_cast (show 0 < complexity g p by unfold Stable complexity at *; omega)
  have hA := Analysis.marked_A_pos Y hY
  have hΘ := Analysis.marked_Theta_pos Y hY
  have hsqrt : Real.sqrt (complexity g p : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hhR).ne'
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  unfold normalizedMarkedModel WGammaScale
  rw [Real.sqrt_div (mul_nonneg hA.le hΘ.le), Real.sqrt_mul Real.pi_pos.le]
  field_simp

/-- A fixed positive marking count has the exact envelope on the CLOSED
physical parameter interval, uniformly over every stable genus. This uses
only the existing fixed-marking leading prefactor and finite-genus bounds. -/
theorem W_fixed_marking_gamma_envelope (P : PsiTheory) (p : ℕ) (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ g : ℕ, Stable g p → ∀ Y ∈ Icc (0 : ℝ) y₀,
      W P g p Y ≤ C * WGammaScale (complexity g p) Y := by
  obtain ⟨_c, C, _hc, hC, hbound⟩ :=
    TightSeparating.marked_model_relative_all_stable P p hp
  obtain ⟨_a, B, _ha, hB, hkernel⟩ := TightSeparating.kernel_scale_factor_bounds
  refine ⟨C / Real.pi * B, by positivity, ?_⟩
  intro g hs Y hY
  have hopen (t : ℝ) (ht : t ∈ Ico (0 : ℝ) y₀) :
      W P g p t ≤ (C / Real.pi) * ((4 : ℝ) ^ g * normalizedMarkedModel g p t) := by
    have hrel := (hbound g hs t ht).2
    have he : Real.pi * markedF P g p (XR t) / markedModel g p t =
        Real.pi * normalized P g (List.replicate p 0) t / normalizedMarkedModel g p t := by
      simpa only [← mul_div_assoc] using congrArg (fun x : ℝ => Real.pi * x)
        (markedF_div_model_eq_normalized P g p hs t ht)
    rw [he] at hrel
    have hprod := (div_le_iff₀ (normalizedMarkedModel_pos g p hs t ⟨ht.1, ht.2.le⟩)).mp hrel
    calc
      W P g p t = ((4 : ℝ) ^ g *
          (Real.pi * normalized P g (List.replicate p 0) t)) / Real.pi := by
        unfold W
        field_simp
      _ ≤ ((4 : ℝ) ^ g * (C * normalizedMarkedModel g p t)) / Real.pi :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hprod (by positivity)) Real.pi_pos.le
      _ = _ := by ring
  have hWcont : ContinuousOn (W P g p) (Icc (0 : ℝ) y₀) :=
    continuousOn_iff_continuous_domRestrict.mpr (W_continuous_parameter P g p)
  have hNcont : ContinuousOn (fun t : ℝ =>
      (C / Real.pi) * ((4 : ℝ) ^ g * normalizedMarkedModel g p t))
      (Icc (0 : ℝ) y₀) :=
    continuousOn_iff_continuous_domRestrict.mpr
      (continuous_const.mul (continuous_const.mul
        (TightSeparating.normalizedMarkedModel_continuous_closed g p)))
  have hclosure : closure (Ico (0 : ℝ) y₀) = Icc (0 : ℝ) y₀ :=
    closure_Ico (ne_of_lt y₀_pos)
  have hclosed : W P g p Y ≤
      (C / Real.pi) * ((4 : ℝ) ^ g * normalizedMarkedModel g p Y) :=
    le_on_closure hopen (by rwa [hclosure]) (by rwa [hclosure]) (by rwa [hclosure])
  rw [normalizedMarkedModel_gamma_scale g p hs Y hY] at hclosed
  calc
    W P g p Y ≤ (C / Real.pi) * (WGammaScale (complexity g p) Y *
        (Real.sqrt (A Y * Theta Y) / Real.sqrt Real.pi)) := hclosed
    _ ≤ (C / Real.pi) * (WGammaScale (complexity g p) Y * B) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hkernel Y hY).2
          (WGammaScale_pos _ (by unfold Stable complexity at *; omega) Y hY).le)
        (div_pos hC Real.pi_pos).le
    _ = _ := by ring

/-- The new all-marking envelope, uniformly in every positive marking
count, every stable genus and the complete closed physical interval. -/
theorem W_all_marking_gamma_envelope (P : PsiTheory) :
    ∃ C : ℝ, 0 < C ∧ ∀ g p : ℕ, 1 ≤ p → Stable g p →
      ∀ Y ∈ Icc (0 : ℝ) y₀,
      W P g p Y ≤ C * Real.Gamma (complexity g p : ℝ) *
        (A Y)⁻¹ ^ complexity g p / Real.sqrt (complexity g p : ℝ) := by
  obtain ⟨C₁, hC₁, hOne⟩ := W_fixed_marking_gamma_envelope P 1 (by norm_num)
  obtain ⟨C₂, hC₂, hTwo⟩ := W_fixed_marking_gamma_envelope P 2 (by norm_num)
  obtain ⟨X, hX, hRatio⟩ := W_one_genus_ratio_abs_uniform P
  let C := C₁ + C₂ + X * C₁
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro g p hp hs Y hY
  have hscale : 0 ≤ WGammaScale (complexity g p) Y :=
    (WGammaScale_pos _ (by unfold Stable complexity at *; omega) Y hY).le
  suffices W P g p Y ≤ C * WGammaScale (complexity g p) Y by
    simpa only [WGammaScale, mul_div_assoc, mul_assoc] using this
  by_cases hp1 : p = 1
  · subst p
    exact (hOne g hs Y hY).trans (mul_le_mul_of_nonneg_right
      (show C₁ ≤ C by dsimp [C]; nlinarith) hscale)
  rcases Nat.even_or_odd p with heven | hodd
  · obtain ⟨j, hj⟩ := heven
    let t := j - 1
    have hpt : p = 2 + 2 * t := by dsimp [t]; omega
    have hgen := W_genus_exchange_iterated P (g + t) 2 t (by omega) (by norm_num) Y hY
    have hsame : complexity (g + t) 2 = complexity g p := by
      unfold complexity
      omega
    have hstable : Stable (g + t) 2 := by unfold Stable at *; omega
    have hgen' : W P g p Y ≤ W P (g + t) 2 Y := by
      simpa only [Nat.add_sub_cancel, ← hpt] using hgen
    exact (hgen'.trans (by simpa only [hsame] using hTwo (g + t) hstable Y hY)).trans
      (mul_le_mul_of_nonneg_right (show C₂ ≤ C by dsimp [C]; nlinarith) hscale)
  · obtain ⟨j, hj⟩ := hodd
    let t := j - 1
    have hpt : p = 3 + 2 * t := by dsimp [t]; omega
    have hgen := W_genus_exchange_iterated P (g + t) 3 t (by omega) (by norm_num) Y hY
    have hgen' : W P g p Y ≤ W P (g + t) 3 Y := by
      simpa only [Nat.add_sub_cancel, ← hpt] using hgen
    have hsame : complexity (g + t + 1) 1 = complexity g p := by
      unfold complexity
      omega
    have hstable : Stable (g + t + 1) 1 := by unfold Stable; omega
    have hden : 0 < W P (g + t + 1) 1 Y := W_pos P _ _ (by norm_num) hstable Y hY
    have hratio : W P (g + t) 3 Y ≤ X * W P (g + t + 1) 1 Y := by
      have h := (le_abs_self _).trans (hRatio (g + t + 1) (by omega) Y hY)
      have h' := (div_le_iff₀ hden).mp h
      simpa only [Nat.add_sub_cancel] using h'
    calc
      W P g p Y ≤ X * W P (g + t + 1) 1 Y := hgen'.trans hratio
      _ ≤ X * (C₁ * WGammaScale (complexity g p) Y) :=
        mul_le_mul_of_nonneg_left (by simpa only [hsame] using hOne _ hstable Y hY) hX.le
      _ ≤ C * WGammaScale (complexity g p) Y := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          (show X * C₁ ≤ C by dsimp [C]; linarith) hscale

end WP
