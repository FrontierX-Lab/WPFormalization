import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualVerticalMatrixEquation
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualSpectralPicardBounds
import Mathlib.Analysis.ODE.Gronwall

/-! Angular propagation for the actual spectral equation at fixed radius. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.Analysis.PainleveSpectralActual

open Complex Matrix Set PainleveKapaevActual
open scoped Matrix.Norms.Elementwise

/-- The diagonal rescaling of the actual column at radius `t²`. -/
def angularBalance (t : ℝ) : Mat2 := Matrix.diagonal ![1, (t : ℂ)]

private theorem angularBalance_inverse (t : ℝ) (ht : 1 ≤ t) :
    Matrix.diagonal ![1, (t : ℂ)⁻¹] * angularBalance t = 1 := by
  have h : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  rw [angularBalance, Matrix.diagonal_mul_diagonal]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal, h]

/-- Removing the original real balancing diagonal increases the matrix norm
by at most the fixed multiplication factor. -/
theorem norm_unbalanced_spectral_projection {t : ℝ} (ht : 1 ≤ t) (F J : Mat2) :
    ‖F * J‖ ≤ 2 * ‖angularBalance t * F * J‖ := by
  let D := angularBalance t
  let Di : Mat2 := Matrix.diagonal ![1, (t : ℂ)⁻¹]
  have hDiD : Di * D = 1 := angularBalance_inverse t ht
  have hDi : ‖Di‖ ≤ 1 := by
    apply (Matrix.norm_le_iff zero_le_one).mpr
    intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Di,Matrix.diagonal,abs_of_nonneg (zero_le_one.trans ht),inv_le_one_of_one_le₀ ht]
  calc
    _ = ‖Di * (D * F * J)‖ := by rw [←mul_assoc Di,←mul_assoc Di,hDiD,one_mul]
    _ ≤ 2 * ‖Di‖ * ‖D * F * J‖ := mat2_norm_mul_le _ _
    _ ≤ _ := by gcongr; linarith

private def angularLaxBudget (k : ℤ) (x : ℂ) : ℝ :=
  ‖deriv (actualKapaevY k) x‖ + 2 + 2 * ‖actualKapaevY k x‖ + ‖x‖ + 2 * ‖actualKapaevY k x‖^2

private theorem angularLaxBudget_pos (k : ℤ) (x : ℂ) : 0 < angularLaxBudget k x := by
  unfold angularLaxBudget
  positivity

private theorem angular_lax_norm_bound (k : ℤ) (x lam : ℂ) (t : ℝ) (ht : 1 ≤ t)
    (hLam : ‖lam‖ = t^2) :
    ‖angularBalance t * actualLaxA k lam x * Matrix.diagonal ![1, (t : ℂ)⁻¹]‖ ≤
      angularLaxBudget k x * t^3 := by
  let y := actualKapaevY k x
  let z := deriv (actualKapaevY k) x
  let C := angularLaxBudget k x
  have hC : 0 ≤ C := (angularLaxBudget_pos k x).le
  have ht₀ : 0 ≤ t := zero_le_one.trans ht
  have ht₁ : 0 < t := zero_lt_one.trans_le ht
  have h3 : 1 ≤ t^3 := one_le_pow₀ ht
  have h4 : 1 ≤ t^4 := one_le_pow₀ ht
  have h24 : t^2 ≤ t^4 := pow_le_pow_right₀ ht (by decide)
  have h12 : 1 ≤ t^2 := one_le_pow₀ ht
  have hY : 0 ≤ ‖y‖ := norm_nonneg _
  have hx : 0 ≤ ‖x‖ := norm_nonneg _
  have hz : 0 ≤ ‖z‖ := norm_nonneg _
  have hDiag : ‖z‖ ≤ C * t^3 := by
    calc
      ‖z‖ ≤ C := by unfold C angularLaxBudget; linarith [norm_nonneg (actualKapaevY k x), norm_nonneg x, sq_nonneg ‖actualKapaevY k x‖]
      _ ≤ C * t^3 := le_mul_of_one_le_right hC h3
  have hU : ‖2 * lam^2 + 2*y*lam + x + 2*y^2‖ ≤ C*t^4 := by
    calc
      _ ≤ ‖2 * lam^2‖ + ‖2*y*lam‖ + ‖x‖ + ‖2*y^2‖ := by
        calc
          _ ≤ ‖2*lam^2 + 2*y*lam + x‖ + ‖2*y^2‖ := norm_add_le _ _
          _ ≤ (‖2*lam^2 + 2*y*lam‖ + ‖x‖) + ‖2*y^2‖ := add_le_add_left (norm_add_le _ _) _
          _ ≤ _ := add_le_add_left (add_le_add_left (norm_add_le _ _) _) _
      _ = 2*t^4 + 2*‖y‖*t^2 + ‖x‖ + 2*‖y‖^2 := by
        rw [norm_mul, norm_pow, norm_mul, norm_mul, norm_mul, norm_pow, hLam]
        norm_num
        ring
      _ ≤ C*t^4 := by
        unfold C angularLaxBudget
        change _ ≤ (‖z‖+2+2*‖y‖+‖x‖+2*‖y‖^2)*t^4
        have h1 := mul_le_mul_of_nonneg_left h24 (show 0 ≤ 2*‖y‖ by positivity)
        have h2 := le_mul_of_one_le_right hx h4
        have h3' := le_mul_of_one_le_right (show 0 ≤ 2*‖y‖^2 by positivity) h4
        nlinarith [mul_nonneg hz (pow_nonneg ht₀ 4)]
  have hD : ‖2 * (lam - y)‖ ≤ C*t^2 := by
    calc
      _ ≤ 2*(t^2+‖y‖) := by
        rw [norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
        exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans_eq (by rw [hLam])) (by norm_num)
      _ ≤ C*t^2 := by
        unfold C angularLaxBudget
        change _ ≤ (‖z‖+2+2*‖y‖+‖x‖+2*‖y‖^2)*t^2
        have h1 := le_mul_of_one_le_right hY h12
        nlinarith [mul_nonneg hz (pow_nonneg ht₀ 2),mul_nonneg hx (pow_nonneg ht₀ 2),
          mul_nonneg (sq_nonneg ‖y‖) (pow_nonneg ht₀ 2)]
  apply (Matrix.norm_le_iff (by positivity)).mpr
  intro i j
  rw [Matrix.mul_diagonal, angularBalance, Matrix.diagonal_mul]
  fin_cases i <;> fin_cases j <;>
    norm_num [actualLaxA, Matrix.cons_val_zero, Matrix.cons_val_one]
  · exact hDiag
  · rw [abs_of_nonneg ht₀]
    exact (mul_le_mul_of_nonneg_right hU (inv_nonneg.mpr ht₀)).trans_eq (by field_simp; ring)
  · rw [abs_of_nonneg ht₀]
    have h := (mul_le_mul_of_nonneg_left hD ht₀).trans_eq (by ring : t * (C*t^2) = C*t^3)
    simpa [norm_mul, y] using h
  · rw [abs_of_nonneg ht₀]
    calc
      _ = ‖z‖ := by field_simp; rfl
      _ ≤ _ := hDiag

def angularSpectralPoint (t θ direction b : ℝ) : ℂ :=
  (t : ℂ)^2 * Complex.exp (((θ + direction*b : ℝ) : ℂ)*I)

theorem angularSpectralPoint_norm (t θ direction b : ℝ) :
    ‖angularSpectralPoint t θ direction b‖ = t^2 := by
  rw [angularSpectralPoint,norm_mul,norm_pow,Complex.norm_real,Complex.norm_exp]
  simp [Complex.mul_re, sq_abs]

/-- On a true circular arc the balanced actual Lax solution has angular growth
bounded at the correct scale `t⁵`. The fixed right factor can select either column. -/
theorem actual_angular_spectral_transport (k : ℤ) (x : ℂ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (F : ℂ → Mat2),
      (∀ w : ℂ, HasDerivAt F (actualLaxA k w x * F w) w) →
      ∀ (J : Mat2) (t θ direction b : ℝ), 1 ≤ t → |direction| = 1 → 0 ≤ b →
      ‖angularBalance t * F (angularSpectralPoint t θ direction b) * J‖ ≤
        ‖angularBalance t * F (angularSpectralPoint t θ direction 0) * J‖ *
          Real.exp (K * t^5 * b) := by
  let C := angularLaxBudget k x
  refine ⟨2*C,by positivity [angularLaxBudget_pos k x],?_⟩
  intro F hF J t θ direction b ht hd hb
  let P := angularSpectralPoint t θ direction
  let D := angularBalance t
  let Di : Mat2 := Matrix.diagonal ![1, (t : ℂ)⁻¹]
  let G (s : ℝ) := D * F (P s) * J
  let v (s : ℝ) := (direction : ℂ)*I*P s
  let V (s : ℝ) := v s • (D * actualLaxA k (P s) x * Di * G s)
  have hDi : Di*D = 1 := angularBalance_inverse t ht
  have hPD (s : ℝ) : HasDerivAt P (v s) s := by
    have hθ := ((hasDerivAt_id s).const_mul direction).const_add θ
    have he := ((hθ.ofReal_comp).mul_const I).cexp.const_mul ((t : ℂ)^2)
    apply he.congr_deriv
    simp only [P,v,angularSpectralPoint,id_eq,mul_one,Complex.ofReal_add,Complex.ofReal_mul]
    ring
  have hVD (s : ℝ) : ‖v s‖ = t^2 := by
    simp [v,P,Complex.norm_real,hd,angularSpectralPoint_norm]
  have hG (s : ℝ) : HasDerivAt G (V s) s := by
    have h := (hF (P s)).scomp s (hPD s)
    have h' := PainleveVerticalActual.mat2_hasDerivAt_mul_real (hasDerivAt_const s D) h
    have h'' := PainleveVerticalActual.mat2_hasDerivAt_mul_real h' (hasDerivAt_const s J)
    apply h''.congr_deriv
    change (0*F (P s) + D * (v s • (actualLaxA k (P s) x * F (P s)))) * J +
      (D*F (P s))*0 = V s
    simp only [V,G,zero_mul,zero_add,mul_zero,add_zero,Matrix.mul_smul,Matrix.smul_mul]
    simp only [mul_assoc, ←mul_assoc Di D, hDi, one_mul]
  have hNorm (s : ℝ) : ‖V s‖ ≤ (2*C*t^5)*‖G s‖ := by
    have hA := angular_lax_norm_bound k x (P s) t ht (angularSpectralPoint_norm t θ direction s)
    change ‖D * actualLaxA k (P s) x * Di‖ ≤ C*t^3 at hA
    calc
      _ = t^2 * ‖D * actualLaxA k (P s) x * Di * G s‖ := by
        change ‖v s • (D * actualLaxA k (P s) x * Di * G s)‖ = _
        rw [norm_smul,hVD]
      _ ≤ t^2 * (2*‖D * actualLaxA k (P s) x * Di‖ * ‖G s‖) :=
        mul_le_mul_of_nonneg_left (mat2_norm_mul_le _ _) (sq_nonneg _)
      _ ≤ t^2 * (2*(C*t^3) * ‖G s‖) := by gcongr
      _ = _ := by ring
  have hCont : Continuous G := continuous_iff_continuousAt.mpr fun s => (hG s).continuousAt
  have h := norm_le_gronwallBound_of_norm_deriv_right_le hCont.continuousOn
    (f' := V) (δ := ‖G 0‖) (K := 2*C*t^5) (ε := 0)
    (fun s _ => (hG s).hasDerivWithinAt) le_rfl (fun s _ => by simpa only [add_zero] using hNorm s)
    b (show b ∈ Icc 0 b from ⟨hb,le_rfl⟩)
  simpa only [gronwallBound_ε0,sub_zero] using h

#print axioms actual_angular_spectral_transport
#print axioms norm_unbalanced_spectral_projection

end WP.Analysis.PainleveSpectralActual
