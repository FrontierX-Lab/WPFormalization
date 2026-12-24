import Papers.WP.Proof.Volumes.IndependentCuspLogarithm
import Papers.WP.Proof.Analysis.ChainCuspSummation
import Papers.WP.Proof.Analysis.VolumeProfileRegular

noncomputable section
namespace WP.Analysis
open Set

lemma chainCuspLogProfile_linear_lower (l : ℝ) (hl : 0≤l) :
    -2*l ≤ chainCuspLogProfile l := by
  have hc := volume_profile_C_log_comparison l 0 hl (by norm_num)
  have hC : 0 < profileC l := volume_profile_C_pos l hl
  have hp : 0 < 4*Real.pi^2 := by positivity
  have hq : 0 < 1+l/2 := by positivity
  have hlog := Real.log_le_sub_one_of_pos hq
  rw [show profileC 0=4*Real.pi^2 by simp [profileC]] at hc
  simp only [sub_zero, abs_of_nonneg hl, min_eq_right hl, add_zero, div_one] at hc
  rw [chainCuspLogProfile_eq_log_profileC l hl]
  have he : 2*profileC l/(4*Real.pi^2*(2+l)) =
      (profileC l/(4*Real.pi^2))/(1+l/2) := by field_simp
  rw [he, Real.log_div (div_pos hC hp).ne' hq.ne', Real.log_div hC.ne' hp.ne']
  linarith [(abs_le.mp hc).1]

lemma chainCuspLogProfile_abs_linear (l : ℝ) (hl : 0≤l) :
    |chainCuspLogProfile l| ≤ 2*l := by
  have hu := chainCuspLogProfile_antitoneOn (show (0:ℝ)∈Ici 0 by simp) hl hl
  rw [chainCuspLogProfile_zero] at hu
  exact abs_le.mpr ⟨by simpa only [neg_mul] using chainCuspLogProfile_linear_lower l hl, by linarith⟩

end WP.Analysis
namespace WP

/-- A finite logarithmic product estimate from the actual cusp-ratio errors. -/
lemma normalizedVolume_log_lower_of_cusp_errors (P : PsiTheory) (g n : ℕ)
    (hg : 2≤g) (hclosed : 0<volumeModel P g 0) (C : ℝ) (hC : 0≤C)
    (hsmall : C/(g:ℝ)≤1/2)
    (herror : ∀j : ℕ, |(volumeModel P g (j+1)/(2*g*volumeModel P g j))/profileC ((j:ℝ)/g)-1|≤C/g) :
    Real.log (normalizedVolume P g 0) -
      (2*(n:ℝ)^2+(2*C+2)*n)/g ≤ Real.log (normalizedVolume P g n) := by
  have hgr : (0:ℝ)<g := by exact_mod_cast (show 0<g by omega)
  have hsteps (j : ℕ) := diagonal_cusp_log_increment_error_independent P g j hg hclosed C hC hsmall (herror j)
  have hsum := Analysis.chain_log_increment_sum
    (fun j => Real.log (normalizedVolume P g j))
    (fun j => Analysis.chainCuspLogProfile ((j:ℝ)/g)) ((2*C+2)/g)
    (by positivity) hsteps n
  have hprof : -2*(n:ℝ)^2/g ≤ ∑ j∈Finset.range n,Analysis.chainCuspLogProfile ((j:ℝ)/g) := by
    calc
      _ = ∑ _j∈Finset.range n,-2*(n:ℝ)/g := by simp; ring
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro j hj
        have hjn : (j:ℝ)≤n := by exact_mod_cast (show j≤n by have := Finset.mem_range.mp hj; omega)
        have hh := Analysis.chainCuspLogProfile_linear_lower ((j:ℝ)/g) (by positivity)
        have hdiv := div_le_div_of_nonneg_right hjn hgr.le
        calc
          -2*(n:ℝ)/g = -2*((n:ℝ)/g) := by ring
          _ ≤ -2*((j:ℝ)/g) := mul_le_mul_of_nonpos_left hdiv (by norm_num)
          _ ≤ _ := hh
  have he : (2*(n:ℝ)^2+(2*C+2)*n)/g = 2*(n:ℝ)^2/g + n*((2*C+2)/g) := by ring
  rw [he]
  linear_combination hprof + (abs_le.mp hsum).1

/-- Finite cusp products have a two-sided error in logarithmic normalization. -/
lemma normalizedVolume_log_difference_of_cusp_errors (P : PsiTheory) (g n : ℕ)
    (hg : 2≤g) (hclosed : 0<volumeModel P g 0) (C : ℝ) (hC : 0≤C)
    (hsmall : C/(g:ℝ)≤1/2)
    (herror : ∀j : ℕ, |(volumeModel P g (j+1)/(2*g*volumeModel P g j))/profileC ((j:ℝ)/g)-1|≤C/g) :
    |Real.log (normalizedVolume P g n)-Real.log (normalizedVolume P g 0)| ≤
      (2*(n:ℝ)^2+(2*C+2)*n)/g := by
  have hgr : (0:ℝ)<g := by exact_mod_cast (show 0<g by omega)
  have hsteps (j : ℕ) := diagonal_cusp_log_increment_error_independent P g j hg hclosed C hC hsmall (herror j)
  have hsum := Analysis.chain_log_increment_sum
    (fun j => Real.log (normalizedVolume P g j))
    (fun j => Analysis.chainCuspLogProfile ((j:ℝ)/g)) ((2*C+2)/g)
    (by positivity) hsteps n
  have hprof : |∑j∈Finset.range n,Analysis.chainCuspLogProfile ((j:ℝ)/g)| ≤ 2*(n:ℝ)^2/g := by
    calc
      _ ≤ ∑j∈Finset.range n,|Analysis.chainCuspLogProfile ((j:ℝ)/g)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑_j∈Finset.range n,2*(n:ℝ)/g := by
        apply Finset.sum_le_sum
        intro j hj
        have hjn : (j:ℝ)≤n := by exact_mod_cast (show j≤n by have := Finset.mem_range.mp hj; omega)
        exact (Analysis.chainCuspLogProfile_abs_linear _ (by positivity)).trans
          (by simpa only [mul_div_assoc] using (mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right hjn hgr.le) (show (0:ℝ)≤2 by norm_num)))
      _ = _ := by simp; ring
  have ht := abs_add_le
    (Real.log (normalizedVolume P g n)-Real.log (normalizedVolume P g 0)-
      ∑j∈Finset.range n,Analysis.chainCuspLogProfile ((j:ℝ)/g))
    (∑j∈Finset.range n,Analysis.chainCuspLogProfile ((j:ℝ)/g))
  simp only [sub_add_cancel] at ht
  calc
    _ ≤ _ := ht
    _ ≤ n*((2*C+2)/g)+2*(n:ℝ)^2/g := add_le_add hsum hprof
    _ = _ := by ring

lemma normalizedVolume_ratio_error_of_cusp_errors (P : PsiTheory) (g n : ℕ)
    (hg : 2≤g) (hclosed : 0<volumeModel P g 0) (C : ℝ) (hC : 0≤C)
    (hsmall : C/(g:ℝ)≤1/2)
    (herror : ∀j : ℕ, |(volumeModel P g (j+1)/(2*g*volumeModel P g j))/profileC ((j:ℝ)/g)-1|≤C/g)
    (hsize : (2*(n:ℝ)^2+(2*C+2)*n)/g ≤ 1) :
    |normalizedVolume P g n/normalizedVolume P g 0-1| ≤
      (4*(n:ℝ)^2+(4*C+4)*n)/g := by
  have hpos (j : ℕ) : 0<normalizedVolume P g j := by
    unfold normalizedVolume
    exact div_pos (diagonal_volume_pos_from_closed_independent P g hg hclosed j) (by positivity)
  have hh := normalizedVolume_log_difference_of_cusp_errors P g n hg hclosed C hC hsmall herror
  have he : Real.exp (Real.log (normalizedVolume P g n)-Real.log (normalizedVolume P g 0)) =
      normalizedVolume P g n/normalizedVolume P g 0 := by
    rw [Real.exp_sub, Real.exp_log (hpos n), Real.exp_log (hpos 0)]
  rw [← he]
  calc
    _ ≤ 2*|Real.log (normalizedVolume P g n)-Real.log (normalizedVolume P g 0)| :=
      Real.abs_exp_sub_one_le (hh.trans hsize)
    _ ≤ 2*((2*(n:ℝ)^2+(2*C+2)*n)/g) := mul_le_mul_of_nonneg_left hh (by norm_num)
    _ = _ := by ring

lemma normalizedVolume_exp_lower_of_cusp_errors (P : PsiTheory) (g n : ℕ)
    (hg : 2≤g) (hclosed : 0<volumeModel P g 0) (C : ℝ) (hC : 0≤C)
    (hsmall : C/(g:ℝ)≤1/2)
    (herror : ∀j : ℕ, |(volumeModel P g (j+1)/(2*g*volumeModel P g j))/profileC ((j:ℝ)/g)-1|≤C/g) :
    normalizedVolume P g 0 * Real.exp (-(2*(n:ℝ)^2+(2*C+2)*n)/g) ≤ normalizedVolume P g n := by
  have h := Real.exp_le_exp.mpr (normalizedVolume_log_lower_of_cusp_errors P g n hg hclosed C hC hsmall herror)
  have hpos (j : ℕ) : 0<normalizedVolume P g j := by
    unfold normalizedVolume
    exact div_pos (diagonal_volume_pos_from_closed_independent P g hg hclosed j) (by positivity)
  rw [Real.exp_sub, Real.exp_log (hpos 0), Real.exp_log (hpos n)] at h
  rw [show -(2*(n:ℝ)^2+(2*C+2)*n)/g = -((2*(n:ℝ)^2+(2*C+2)*n)/g) by ring, Real.exp_neg]
  simpa only [div_eq_mul_inv] using h

lemma critical_cusp_loss_bound (A C : ℝ) (hA : 0≤A) (hC : 0≤C)
    (g n : ℕ) (hg : 1≤g) (hn : (n:ℝ)≤A*Real.sqrt (g:ℝ)) :
    (2*(n:ℝ)^2+(2*C+2)*n)/g ≤ 2*A^2+(2*C+2)*A := by
  have hgr : (1:ℝ)≤g := by exact_mod_cast hg
  have hgp : (0:ℝ)<g := by linarith
  have hs : (Real.sqrt (g:ℝ))^2=(g:ℝ) := Real.sq_sqrt hgp.le
  have hsnon := Real.sqrt_nonneg (g:ℝ)
  have hsg : Real.sqrt (g:ℝ)≤(g:ℝ) := by nlinarith
  have hng : (n:ℝ)≤A*g := hn.trans (mul_le_mul_of_nonneg_left hsg hA)
  have hns : (n:ℝ)^2 ≤ A^2*g := by
    have hsq := sq_le_sq₀ (Nat.cast_nonneg n) (mul_nonneg hA hsnon) |>.mpr hn
    nlinarith
  apply (div_le_iff₀ hgp).mpr
  have hm := mul_le_mul_of_nonneg_left hng (by linarith : 0≤2*C+2)
  nlinarith

lemma normalizedVolume_critical_lower_of_cusp_errors (P : PsiTheory) (A C : ℝ)
    (hA : 0≤A) (hC : 0≤C) (g n : ℕ) (hg : 2≤g) (hclosed : 0<volumeModel P g 0)
    (hsmall : C/(g:ℝ)≤1/2)
    (herror : ∀j : ℕ, |(volumeModel P g (j+1)/(2*g*volumeModel P g j))/profileC ((j:ℝ)/g)-1|≤C/g)
    (hn : (n:ℝ)≤A*Real.sqrt (g:ℝ)) :
    normalizedVolume P g 0 * Real.exp (-(2*A^2+(2*C+2)*A)) ≤ normalizedVolume P g n := by
  have hnorm : 0≤normalizedVolume P g 0 := by unfold normalizedVolume; positivity
  calc
    _ ≤ normalizedVolume P g 0 * Real.exp (-(2*(n:ℝ)^2+(2*C+2)*n)/g) := by
      apply mul_le_mul_of_nonneg_left _ hnorm
      apply Real.exp_le_exp.mpr
      have h := critical_cusp_loss_bound A C hA hC g n (by omega) hn
      convert neg_le_neg h using 1
      ring
    _ ≤ _ := normalizedVolume_exp_lower_of_cusp_errors P g n hg hclosed C hC hsmall herror

end WP
