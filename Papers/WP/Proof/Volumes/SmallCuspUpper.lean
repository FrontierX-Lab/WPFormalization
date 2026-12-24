import Papers.WP.Proof.Volumes.FixedCuspsProved

/-! Global boundedness at each fixed number of cusps, from the independent
fixed-cusp asymptotic and a finite initial segment. -/
noncomputable section
namespace WP

def criticalVolumeScale (g n : ℕ) : ℝ :=
  (4*Real.pi^2)^(complexity g n-1)*Real.Gamma (complexity g n)/
    Real.sqrt (complexity g n)

lemma criticalVolumeScale_factorial (g n : ℕ) (hs : Stable g n) :
    criticalVolumeScale g n =
      ((2*g+n-3).factorial:ℝ)*(4*Real.pi^2)^(2*g+n-3)/
        Real.sqrt (complexity g n) := by
  have hc : complexity g n = (2*g+n-3)+1 := by unfold complexity Stable at *; omega
  unfold criticalVolumeScale
  rw [hc, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, Real.Gamma_nat_eq_factorial]
  ring

lemma criticalVolumeScale_pos (g n : ℕ) (hs : Stable g n) :
    0<criticalVolumeScale g n := by
  rw [criticalVolumeScale_factorial g n hs]
  have hc : 0<complexity g n := by unfold complexity Stable at *; omega
  positivity

lemma fixedCuspLeadingScale_le_critical (g n : ℕ) (hg : 1≤g) (hn : n≤g)
    (hs : Stable g n) : fixedCuspLeadingScale g n ≤ criticalVolumeScale g n := by
  have hgp : (0:ℝ)<g := by exact_mod_cast (show 0<g by omega)
  have hdc : (complexity g n:ℝ)≤3*(g:ℝ) := by
    exact_mod_cast (show complexity g n≤3*g by unfold complexity; omega)
  have hd : (complexity g n:ℝ)≤Real.pi*g :=
    hdc.trans (mul_le_mul_of_nonneg_right Real.pi_gt_three.le hgp.le)
  have hc : (0:ℝ)<complexity g n := by
    exact_mod_cast (show 0<complexity g n by unfold complexity Stable at *; omega)
  rw [fixedCuspLeadingScale, criticalVolumeScale_factorial g n hs]
  exact div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr hc)
    (Real.sqrt_le_sqrt hd)

/-- The original asymptotic is used only for large genus; finitely many
remaining stable types are controlled by their actual numerical values. -/
theorem fixed_cusp_uniform_scale_upper_proved (P : PsiTheory) (n : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∀g : ℕ, Stable g n →
      volumeModel P g n≤C*criticalVolumeScale g n := by
  obtain ⟨B,hB,G,h⟩ := fixed_cusps_error_one_proved P n
  obtain ⟨N,hN⟩ := exists_nat_gt B
  let M := max (max G n) (N+1)
  let C : ℝ := 2+∑g∈Finset.range M, |volumeModel P g n/criticalVolumeScale g n|
  have hsum : 0≤∑g∈Finset.range M, |volumeModel P g n/criticalVolumeScale g n| := by
    exact Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hC : 2≤C := by dsimp[C]; linarith
  refine ⟨C,by linarith,?_⟩
  intro g hs
  have hscale := criticalVolumeScale_pos g n hs
  by_cases hgM : M≤g
  · have hg1 : 1≤g := by dsimp[M] at hgM; omega
    have hgp : (0:ℝ)<g := by exact_mod_cast (show 0<g by omega)
    have hNg : (N:ℝ)≤g := by exact_mod_cast (show N≤g by dsimp[M] at hgM; omega)
    have hsmall : B/(g:ℝ)≤1 := (div_le_one hgp).mpr (by linarith)
    have he := h g (by dsimp[M] at hgM; omega)
    have hratio : volumeModel P g n/fixedCuspLeadingScale g n≤2 := by
      linarith [(abs_le.mp he).2]
    have hf := fixedCuspLeadingScale_pos_independent g n hg1
    calc
      volumeModel P g n ≤ 2*fixedCuspLeadingScale g n := (div_le_iff₀ hf).mp hratio
      _ ≤ 2*criticalVolumeScale g n := mul_le_mul_of_nonneg_left
        (fixedCuspLeadingScale_le_critical g n hg1 (by dsimp[M] at hgM; omega) hs) (by norm_num)
      _ ≤ C*criticalVolumeScale g n := mul_le_mul_of_nonneg_right hC hscale.le
  · have hmem : g∈Finset.range M := Finset.mem_range.mpr (by omega)
    have hle := Finset.single_le_sum (fun j (_ : j∈Finset.range M) =>
      abs_nonneg (volumeModel P j n/criticalVolumeScale j n)) hmem
    have hratio : volumeModel P g n/criticalVolumeScale g n≤C := by
      have := le_abs_self (volumeModel P g n/criticalVolumeScale g n)
      dsimp[C]
      linarith
    exact (div_le_iff₀ hscale).mp hratio

theorem small_cusps_uniform_scale_upper_proved (P : PsiTheory) :
    ∃ C : ℝ, 0<C ∧ ∀g n : ℕ, n≤3 → Stable g n →
      volumeModel P g n≤C*criticalVolumeScale g n := by
  choose C hC h using fixed_cusp_uniform_scale_upper_proved P
  let D : ℝ := 1+∑n∈Finset.range 4, C n
  have hsum : 0≤∑n∈Finset.range 4, C n := Finset.sum_nonneg (fun n _ => (hC n).le)
  refine ⟨D,by dsimp[D]; linarith,?_⟩
  intro g n hn hs
  have hle := Finset.single_le_sum (fun j (_ : j∈Finset.range 4) => (hC j).le)
    (Finset.mem_range.mpr (show n<4 by omega))
  have hCD : C n≤D := by dsimp[D]; linarith
  exact (h n g hs).trans (mul_le_mul_of_nonneg_right hCD (criticalVolumeScale_pos g n hs).le)

end WP
