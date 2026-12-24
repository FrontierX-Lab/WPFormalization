import Papers.WP.Proof.Volumes.FixedCuspsProved

/-! The exact critical-cusp lower bound, obtained from independent actual
cusp ratios and the true closed initial normalization. -/
noncomputable section
namespace WP

lemma normalizedVolume_closed_lower_of_error (P : PsiTheory) (g : ℕ) (hg : 1≤g)
    (B : ℝ) (hb : |volumeModel P g 0/fixedCuspLeadingScale g 0-1|≤B/g)
    (hsmall : B/(g:ℝ)≤1/2) :
    (1/(2*Real.sqrt Real.pi))/Real.sqrt (g:ℝ) ≤ normalizedVolume P g 0 := by
  have hgp : (0:ℝ)<g := by exact_mod_cast (show 0<g by omega)
  have hsg := Real.sqrt_pos.mpr hgp
  have hsp := Real.sqrt_pos.mpr Real.pi_pos
  have he : 1/2 ≤ volumeModel P g 0/fixedCuspLeadingScale g 0 := by
    linarith [(abs_le.mp hb).1]
  rw [volume_over_fixed_scale_eq_normalized, Real.sqrt_mul Real.pi_pos.le] at he
  apply (div_le_iff₀ hsg).mpr
  apply (div_le_iff₀ (mul_pos (by norm_num) hsp)).mpr
  nlinarith

lemma critical_volume_factorial_scale (g n : ℕ) (hg : 2≤g) :
    (4*Real.pi^2)^(complexity g n-1)*Real.Gamma (complexity g n) =
      ((2*g+n-3).factorial:ℝ)*(4*Real.pi^2)^(2*g+n-3) := by
  have hc : complexity g n = (2*g+n-3)+1 := by unfold complexity; omega
  rw [hc, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, Real.Gamma_nat_eq_factorial]
  ring

/-- Original Shen--Wu critical lower bound for every fixed A>0. Neither it
nor any fixed-cusp/first-correction/fixed-genus external volume root is used. -/
theorem shenWu_volume_critical_lower_proof (P : PsiTheory) (A : ℝ) (hA : 0 < A) :
    ∃ c : ℝ, 0 < c ∧ ∃ G : ℕ, ∀ g ≥ G, ∀ n : ℕ,
      (n : ℝ) ≤ A * Real.sqrt (g : ℝ) →
      c * (4 * Real.pi ^ 2) ^ (complexity g n - 1) *
          Real.Gamma (complexity g n) / Real.sqrt (complexity g n) ≤
        volumeModel P g n := by
  obtain ⟨B,hB,GB,hbase⟩ := fixed_cusp_zero_one_error_proved P
  obtain ⟨C,hC,GC,hcusp⟩ := volume_ratios_cusp_all_independent P
  let E : ℝ := Real.exp (-(2*A^2+(2*C+2)*A))
  let c : ℝ := (1/(2*Real.sqrt Real.pi))*E
  have hE : 0<E := Real.exp_pos _
  have hc : 0<c := by dsimp[c]; positivity
  obtain ⟨N,hN⟩ := exists_nat_gt (2*(B+C))
  refine ⟨c,hc,max (max GB GC) (N+2),?_⟩
  intro g hg n hn
  have hg2 : 2≤g := by omega
  have hgp : (0:ℝ)<g := by exact_mod_cast (show 0<g by omega)
  have hNg : (N:ℝ)≤g := by exact_mod_cast (show N≤g by omega)
  have hsmallB : B/(g:ℝ)≤1/2 := (div_le_iff₀ hgp).mpr (by linarith)
  have hsmallC : C/(g:ℝ)≤1/2 := (div_le_iff₀ hgp).mpr (by linarith)
  have hb := (hbase g (by omega)).1
  have hclosed := normalizedVolume_closed_pos_of_error P g (by omega) B hb hsmallB
  have hzero := normalizedVolume_closed_lower_of_error P g (by omega) B hb hsmallB
  have hprod := normalizedVolume_critical_lower_of_cusp_errors P A C hA.le hC.le g n hg2
    hclosed hsmallC (hcusp g (by omega)) hn
  have hnorm : c/Real.sqrt (g:ℝ)≤normalizedVolume P g n := by
    calc
      _ = ((1/(2*Real.sqrt Real.pi))/Real.sqrt (g:ℝ))*E := by dsimp[c]; ring
      _ ≤ normalizedVolume P g 0*E := mul_le_mul_of_nonneg_right hzero hE.le
      _ ≤ _ := hprod
  have hd : (g:ℝ)≤complexity g n := by exact_mod_cast (show g≤complexity g n by unfold complexity; omega)
  have hnorm' : c/Real.sqrt (complexity g n)≤normalizedVolume P g n :=
    (div_le_div_of_nonneg_left hc.le (Real.sqrt_pos.mpr hgp) (Real.sqrt_le_sqrt hd)).trans hnorm
  have hfac : 0<((2*g+n-3).factorial:ℝ)*(4*Real.pi^2)^(2*g+n-3) := by positivity
  calc
    _ = (c/Real.sqrt (complexity g n))*
        (((2*g+n-3).factorial:ℝ)*(4*Real.pi^2)^(2*g+n-3)) := by
      rw [mul_assoc c, critical_volume_factorial_scale g n hg2]
      ring
    _ ≤ normalizedVolume P g n *
        (((2*g+n-3).factorial:ℝ)*(4*Real.pi^2)^(2*g+n-3)) :=
      mul_le_mul_of_nonneg_right hnorm' hfac.le
    _ = _ := by unfold normalizedVolume; field_simp

end WP
