import Mathlib

set_option maxHeartbeats 1000000
noncomputable section
namespace WP.Analysis.V5

lemma finite_amplitude_point_bounds (h C : ℝ) (hh : 1 ≤ h) (hC : 1 ≤ C)
    (z a0 a1 tail d ell : ℂ) (hz : ‖z‖ ≤ 1) (hd : ‖d‖ ≤ C) (hell : ‖ell‖ ≤ C)
    (h0 : ‖a0-(1+d*z)‖ ≤ C*‖z‖^2) (h1 : ‖a1-ell‖ ≤ C*‖z‖)
    (htail : ‖tail‖ ≤ C/h^2) :
    let T := a0+a1/(h:ℂ)+tail
    ‖T‖ ≤ 6*C ∧ ‖T-1‖ ≤ (6*C)*(‖z‖+1/h) ∧
      ‖T-(1+d*z+ell/(h:ℂ))‖ ≤ (6*C)*(‖z‖^2+‖z‖/h+1/h^2) := by
  dsimp only
  have hhp : 0 < h := zero_lt_one.trans_le hh
  have hCp : 0 ≤ C := zero_le_one.trans hC
  have hC6 : C ≤ 6*C := by linarith
  have hhnorm : ‖(h:ℂ)‖ = h := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hhp]
  have hinv : 1/h ≤ 1 := (div_le_iff₀ hhp).mpr (by simpa only [one_mul] using hh)
  have hinv2 : 1/h^2 ≤ 1/h := by
    apply (div_le_div_iff₀ (by positivity : 0 < h^2) hhp).mpr
    nlinarith
  let T := a0+a1/(h:ℂ)+tail
  have hres : ‖T-(1+d*z+ell/(h:ℂ))‖ ≤ C*(‖z‖^2+‖z‖/h+1/h^2) := by
    have he : T-(1+d*z+ell/(h:ℂ)) = (a0-(1+d*z))+(a1-ell)/(h:ℂ)+tail := by dsimp [T];ring
    rw [he]
    calc
      _ ≤ (‖a0-(1+d*z)‖+‖(a1-ell)/(h:ℂ)‖)+‖tail‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ C*‖z‖^2+(C*‖z‖)/h+C/h^2 := by
        rw [norm_div,hhnorm]
        exact add_le_add (add_le_add h0 (div_le_div_of_nonneg_right h1 hhp.le)) htail
      _ = _ := by ring
  have hT1 : ‖T-1‖ ≤ 3*C*‖z‖+2*C/h := by
    have he : T-1 = (T-(1+d*z+ell/(h:ℂ)))+d*z+ell/(h:ℂ) := by ring
    rw [he]
    calc
      _ ≤ (‖T-(1+d*z+ell/(h:ℂ))‖+‖d*z‖)+‖ell/(h:ℂ)‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ C*(‖z‖^2+‖z‖/h+1/h^2)+C*‖z‖+C/h := by
        rw [norm_mul,norm_div,hhnorm]
        exact add_le_add (add_le_add hres (mul_le_mul_of_nonneg_right hd (norm_nonneg _)))
          (div_le_div_of_nonneg_right hell hhp.le)
      _ ≤ _ := by
        have hz2 : ‖z‖^2 ≤ ‖z‖ := by nlinarith [norm_nonneg z]
        have hzdiv : ‖z‖/h ≤ ‖z‖ := by
          apply (div_le_iff₀ hhp).mpr
          nlinarith [norm_nonneg z]
        have he1 := mul_le_mul_of_nonneg_left hz2 hCp
        have he2 := mul_le_mul_of_nonneg_left hzdiv hCp
        have he3 := mul_le_mul_of_nonneg_left hinv2 hCp
        ring_nf at he1 he2 he3 ⊢
        linarith
  refine ⟨?_,?_,?_⟩
  · have ht : ‖T-1‖ ≤ 5*C := by
      apply hT1.trans
      have he1 := mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ 3*C)
      have he2 := mul_le_mul_of_nonneg_left hinv (by positivity : 0 ≤ 2*C)
      ring_nf at he1 he2 ⊢
      linarith
    have hn := norm_add_le (T-1) (1:ℂ)
    simp only [sub_add_cancel,norm_one] at hn
    change ‖T‖ ≤ 6*C
    linarith
  · apply hT1.trans
    have h1 : 0 ≤ ‖z‖ := norm_nonneg _
    have h2 : 0 ≤ 1/h := by positivity
    have he1 := mul_nonneg hCp h1
    have he2 := mul_nonneg hCp h2
    ring_nf at he1 he2 ⊢
    linarith
  · exact hres.trans (mul_le_mul_of_nonneg_right hC6 (by positivity))

end WP.Analysis.V5
