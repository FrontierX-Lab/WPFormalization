import Papers.WP.Proof.Volumes.AllCuspRatios
import Papers.WP.Proof.Volumes.CriticalCuspProduct

/-! The original fixed-cusp leading theorem follows from the independent
small-cusp baselines and actual cusp-ratio estimates. -/
noncomputable section
namespace WP

lemma volume_over_fixed_scale_eq_normalized (P : PsiTheory) (g n : ℕ) :
    volumeModel P g n/fixedCuspLeadingScale g n =
      normalizedVolume P g n * Real.sqrt (Real.pi*g) := by
  unfold normalizedVolume fixedCuspLeadingScale
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

lemma normalizedVolume_closed_pos_of_error (P : PsiTheory) (g : ℕ) (hg : 1≤g)
    (C : ℝ) (he : |volumeModel P g 0/fixedCuspLeadingScale g 0-1|≤C/g)
    (hsmall : C/(g:ℝ)≤1/2) : 0<volumeModel P g 0 := by
  have hs := fixedCuspLeadingScale_pos_independent g 0 hg
  have hpos : 0<volumeModel P g 0/fixedCuspLeadingScale g 0 := by
    linarith [(abs_le.mp he).1]
  exact (div_pos_iff_of_pos_right hs).mp hpos

lemma fixedScale_ratio_product (P : PsiTheory) (g n : ℕ) (hg : 1≤g)
    (hclosed : 0<volumeModel P g 0) :
    volumeModel P g n/fixedCuspLeadingScale g n =
      (normalizedVolume P g n/normalizedVolume P g 0)*
        (volumeModel P g 0/fixedCuspLeadingScale g 0) := by
  rw [volume_over_fixed_scale_eq_normalized, volume_over_fixed_scale_eq_normalized]
  have hpos : 0<normalizedVolume P g 0 := by unfold normalizedVolume; positivity
  field_simp

/-- Fixed n, universal leading constant exactly one; the original fixed-cusp
classical theorem is not used anywhere in this proof or its source imports. -/
theorem fixed_cusps_error_one_proved (P : PsiTheory) (n : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∃ G : ℕ, ∀g≥G,
      |volumeModel P g n/fixedCuspLeadingScale g n-1|≤C/g := by
  obtain ⟨B,hB,GB,hbase⟩ := fixed_cusp_zero_one_error_proved P
  obtain ⟨R,hR,GR,hratio⟩ := volume_ratios_cusp_all_independent P
  let E : ℝ := 2*(n:ℝ)^2+(2*R+2)*n
  have hE : 0≤E := by dsimp[E]; positivity
  obtain ⟨N,hN⟩ := exists_nat_gt (2*(B+R)+E)
  refine ⟨2*E+B+(2*E)*B,by positivity,max (max GB GR) (N+2),?_⟩
  intro g hg
  have hg2 : 2≤g := by omega
  have hgr : (1:ℝ)≤g := by exact_mod_cast (show 1≤g by omega)
  have hgp : (0:ℝ)<g := by linarith
  have hNg : (N:ℝ)≤g := by exact_mod_cast (show N≤g by omega)
  have hsmallB : B/(g:ℝ)≤1/2 := (div_le_iff₀ hgp).mpr (by linarith)
  have hsmallR : R/(g:ℝ)≤1/2 := (div_le_iff₀ hgp).mpr (by linarith)
  have hsize : E/(g:ℝ)≤1 := (div_le_one hgp).mpr (by linarith)
  have hb := (hbase g (by omega)).1
  have hclosed := normalizedVolume_closed_pos_of_error P g (by omega) B hb hsmallB
  have hr := normalizedVolume_ratio_error_of_cusp_errors P g n hg2 hclosed R hR.le
    hsmallR (hratio g (by omega)) hsize
  have hr' : |normalizedVolume P g n/normalizedVolume P g 0-1|≤(2*E)/g := by
    convert hr using 1
    dsimp[E]
    ring
  rw [fixedScale_ratio_product P g n (by omega) hclosed]
  exact volume_ratio_error_product_independent _ _ (2*E) B g hgr (by positivity) hB.le hr' hb

/-- Exact original quantifiers and normalization of External.FixedCusps. -/
theorem fixed_cusps_universal_leading_proof (P : PsiTheory) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, ∃ C : ℝ, 0 < C ∧ ∃ G : ℕ, ∀ g ≥ G,
      |volumeModel P g n /
        ((2*g+n-3).factorial*(4*Real.pi^2)^(2*g+n-3)/Real.sqrt (Real.pi*g))-c| ≤ C/g := by
  exact ⟨1,by norm_num,fun n => fixed_cusps_error_one_proved P n⟩

end WP
