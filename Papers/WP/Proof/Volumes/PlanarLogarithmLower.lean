import Papers.WP.Proof.Volumes.PlanarCoefficientLower
import Papers.WP.Proof.Volumes.PlanarRemainderCircle
import Papers.WP.Proof.Analysis.DarbouxCoefficient

noncomputable section
open Set Filter
open scoped Topology
namespace WP.FixedGenus

lemma planar_exponential_lower_of_coefficients (P : PsiTheory)
    (hcoeff : ∃ a : ℝ, 0<a ∧ ∀ᶠ n : ℕ in atTop,
      a/((n:ℝ)+2) ≤ realCoeff (universalV P) (n+1)*xCritical^(n+1)) :
    ∃ K : ℝ, 0<K ∧ ∀ᶠ n : ℕ in atTop,
      K/((n:ℝ)+2) ≤ normalizedVolume P 0 (n+4)*(2*xCritical)^(n+4) := by
  obtain ⟨a,ha,h⟩ := hcoeff
  have hx := Analysis.critical_x_pos
  refine ⟨8*xCritical^3*a,by positivity,?_⟩
  filter_upwards [h] with n hn
  have he := normalizedVolume_exponential_identity P 0 (n+1)
  simp only [Nat.mul_zero,Nat.add_zero,pow_zero,mul_one] at he
  rw [div_self (by positivity : ((n+1).factorial:ℝ)≠0),mul_one] at he
  change normalizedVolume P 0 (n+4)*(2*xCritical)^(n+4) =
    8*xCritical^3*(realCoeff (universalV P) (n+1)*xCritical^(n+1)) at he
  rw [he]
  have hh := mul_le_mul_of_nonneg_left hn (show 0 ≤ 8*xCritical^3 by positivity)
  convert hh using 1
  ring

lemma planar_logarithm_lower_of_coefficients (P : PsiTheory)
    (hcoeff : ∃ a : ℝ, 0<a ∧ ∀ᶠ n : ℕ in atTop,
      a/((n:ℝ)+2) ≤ realCoeff (universalV P) (n+1)*xCritical^(n+1)) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ n : ℕ in atTop,
      -C*Real.log ((n:ℝ)+5) ≤ Real.log (normalizedVolume P 0 (n+4))+
        ((n+4:ℕ):ℝ)*Real.log (2*xCritical) := by
  obtain ⟨K,hK,hbound⟩ := planar_exponential_lower_of_coefficients P hcoeff
  have hlog5 : 0<Real.log 5 := Real.log_pos (by norm_num)
  let C : ℝ := |Real.log K|/Real.log 5+1
  have hC : 0<C := by dsimp [C];positivity
  refine ⟨C,hC,?_⟩
  filter_upwards [hbound] with n hn
  have hv : 0<normalizedVolume P 0 (n+4) := normalizedVolume_shifted_pos P 0 (n+1)
  have hx : 0<2*xCritical := mul_pos (by norm_num) Analysis.critical_x_pos
  have hh := Real.log_le_log (div_pos hK (by positivity)) hn
  rw [Real.log_div hK.ne' (by positivity),Real.log_mul hv.ne' (pow_ne_zero _ hx.ne'),
    Real.log_pow] at hh
  have hln : Real.log 5 ≤ Real.log ((n:ℝ)+5) :=
    Real.log_le_log (by norm_num) (by linarith [Nat.cast_nonneg (α:=ℝ) n])
  have hlog : Real.log ((n:ℝ)+2) ≤ Real.log ((n:ℝ)+5) :=
    Real.log_le_log (by positivity) (by linarith)
  have hc : -Real.log K ≤ |Real.log K|/Real.log 5*Real.log ((n:ℝ)+5) := by
    calc
      _ ≤ |Real.log K| := neg_le_abs _
      _ = |Real.log K|/Real.log 5*Real.log 5 := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hln (div_nonneg (abs_nonneg _) hlog5.le)
  dsimp [C]
  nlinarith

lemma planar_exact_logarithm_lower_of_coefficients (P : PsiTheory)
    (hcoeff : ∃ a : ℝ, 0<a ∧ ∀ᶠ n : ℕ in atTop,
      a/((n:ℝ)+2) ≤ realCoeff (universalV P) (n+1)*xCritical^(n+1)) :
    ∃ C : ℝ, 0<C ∧ ∃N : ℕ, ∀n≥N, Stable 0 n →
      -C*Real.log ((n:ℝ)+1) ≤ Real.log (normalizedVolume P 0 n)+
        (n:ℝ)*Real.log (2*xCritical) := by
  obtain ⟨C,hC,hbound⟩ := planar_logarithm_lower_of_coefficients P hcoeff
  obtain ⟨N,hN⟩ := eventually_atTop.mp hbound
  refine ⟨C,hC,N+4,?_⟩
  intro n hn _
  have h := hN (n-4) (by omega)
  have he : n-4+4=n := by omega
  have heR : ((n-4:ℕ):ℝ)+5=(n:ℝ)+1 := by
    rw [Nat.cast_sub (by omega : 4≤n)]
    push_cast
    ring
  simpa only [he,heR] using h

/-- A genuine lower bound for the actual planar Taylor coefficients.
The analytic input is constructed from the Bessel inverse and a Cauchy estimate. -/
theorem planar_coefficients_polynomial_lower (P : PsiTheory) :
    ∃ a : ℝ, 0<a ∧ ∀ᶠ n : ℕ in atTop,
      a/((n:ℝ)+2) ≤ realCoeff (universalV P) (n+1)*xCritical^(n+1) := by
  obtain ⟨d⟩ := Analysis.exists_criticalFoldData
  obtain ⟨J,hJ,hcircle⟩ := Analysis.planarRemainder_derivative_circle_integral d P
  let D : ℝ := xCritical*J/(2*Real.pi)
  have hD : 0≤D := div_nonneg (mul_nonneg Analysis.critical_x_pos.le hJ.le) (by positivity)
  apply Analysis.planar_coefficients_lower_of_remainder d P D hD
  intro n
  exact Analysis.realCoeff_lower_of_derivative_circle_integral
    (Analysis.planarRemainder d P) xCritical J Analysis.critical_x_pos
    (fun z hz => Analysis.planarRemainder_analytic d P z (by simpa using hz)) hcircle n

/-- The planar lower half with the exact threshold and stability quantifiers. -/
theorem planar_normalizedVolume_logarithm_lower (P : PsiTheory) :
    ∃ C : ℝ, 0<C ∧ ∃N : ℕ, ∀n≥N, Stable 0 n →
      -C*Real.log ((n:ℝ)+1) ≤ Real.log (normalizedVolume P 0 n)+
        (n:ℝ)*Real.log (2*xCritical) :=
  planar_exact_logarithm_lower_of_coefficients P (planar_coefficients_polynomial_lower P)

end WP.FixedGenus
