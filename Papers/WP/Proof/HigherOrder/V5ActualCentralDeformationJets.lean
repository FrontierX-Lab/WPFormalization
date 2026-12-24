import Papers.WP.Proof.HigherOrder.V5CentralDeformationJets
import Papers.WP.Proof.HigherOrder.V5ActualNormalizedCentralCharts
set_option maxHeartbeats 3000000
noncomputable section
namespace WP.HigherOrder.V5
open WP.Analysis Set Filter
open scoped Topology

lemma actual_central_log_scaled_jets (p:ℕ) (x h:ℝ) (hx:x∈Ioo (0:ℝ) xCritical) (hh:0 < h)
    (L B:ℂ→ℂ) (hL:AnalyticAt ℂ L 0) (hB:AnalyticAt ℂ B 0) (hB0:B 0=0)
    (hLj:∀ n:ℕ, 2 ≤ n → WP.coeff L n=
      ((h*((euler^[n]) extractionS) x/((n.factorial:ℝ)*(Real.sqrt (h*euler Psi x))^n):ℝ):ℂ))
    (hBj:∀ n:ℕ, 1 ≤ n → WP.coeff B n=
      ((((euler^[n]) (fun t=>Real.log (extractionB p t))) x/((n.factorial:ℝ)*(Real.sqrt (h*euler Psi x))^n):ℝ):ℂ))
    (t:ℝ) (n:ℕ) :
    WP.coeff (fixedCentralLog L B t) n=
      ((Real.sqrt h:ℂ)⁻¹)^n*
        Polynomial.eval₂ Complex.ofRealHom ((t:ℂ)*Complex.I) (extractionLogPolynomial p x n) := by
  by_cases hn:n=0
  · subst n
    simp [WP.coeff,fixedCentralLog,hB0,extractionLogPolynomial]
  have hn1:1 ≤ n := by omega
  rw [fixed_central_log_jets L B hL hB t n hn1,hLj (n+2) (by omega),hBj n hn1]
  simp only [extractionLogPolynomial,ite_eq_right hn,Polynomial.eval₂_add,Polynomial.eval₂_monomial,
    Complex.ofRealHom_eq_coe]
  push_cast
  have hv:0 < euler Psi x := mul_pos hx.1 (Psi_deriv_pos_interior x ⟨hx.1.le,hx.2⟩)
  have hroot:(Real.sqrt h:ℂ)≠0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hh).ne'
  have hvroot:(Real.sqrt (euler Psi x):ℂ)≠0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hv).ne'
  have hscale:(Real.sqrt (h*euler Psi x):ℂ)=(Real.sqrt h:ℂ)*(Real.sqrt (euler Psi x):ℂ) := by
    exact_mod_cast Real.sqrt_mul hh.le (euler Psi x)
  have hs:(h:ℂ)=(Real.sqrt h:ℂ)^2 := by exact_mod_cast (Real.sq_sqrt hh.le).symm
  rw [hscale,hs]
  simp only [mul_pow,pow_add,inv_pow]
  field_simp [hroot,hvroot]

lemma actual_central_deformation_jets (p:ℕ) (x h:ℝ) (hx:x∈Ioo (0:ℝ) xCritical) (hh:0 < h)
    (L B:ℂ→ℂ) (hL:AnalyticAt ℂ L 0) (hB:AnalyticAt ℂ B 0) (hB0:B 0=0)
    (hLj:∀ n:ℕ, 2 ≤ n → WP.coeff L n=
      ((h*((euler^[n]) extractionS) x/((n.factorial:ℝ)*(Real.sqrt (h*euler Psi x))^n):ℝ):ℂ))
    (hBj:∀ n:ℕ, 1 ≤ n → WP.coeff B n=
      ((((euler^[n]) (fun t=>Real.log (extractionB p t))) x/((n.factorial:ℝ)*(Real.sqrt (h*euler Psi x))^n):ℝ):ℂ))
    (t:ℝ) (n:ℕ) :
    WP.coeff (fixedCentralDeformation L B t) n=
      ((Real.sqrt h:ℂ)⁻¹)^n*
        Polynomial.eval₂ Complex.ofRealHom ((t:ℂ)*Complex.I) (extractionExpPolynomial p x n) := by
  have ha:(Real.sqrt h:ℂ)⁻¹≠0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hh).ne')
  have hE0:fixedCentralLog L B t 0=0 := by simp [fixedCentralLog,hB0]
  exact extraction_exp_scaled_jets p x ((t:ℂ)*Complex.I) _ ha (fixedCentralLog L B t)
    (fixed_central_log_analytic L B hL hB t) hE0
    (actual_central_log_scaled_jets p x h hx hh L B hL hB hB0 hLj hBj t) n
end WP.HigherOrder.V5
