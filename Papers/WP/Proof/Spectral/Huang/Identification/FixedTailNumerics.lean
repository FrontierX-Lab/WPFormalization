import Papers.WP.Proof.Spectral.Huang.RawUpper.RawTailDomainDefinitions

noncomputable section
namespace WP.V5.Spectral.CoefficientIdentification
open WP.V5.Spectral Real

/-- A genuine fixed-n retained loss. Its size is fixed before genus. -/
def fixedRetainedTheta (κ:ℝ)(n:ℕ) : ℝ := exp (κ*(n:ℝ)*(n+1:ℝ))

lemma fixed_retained_theta_admissible (κ:ℝ)(n g:ℕ)(hκ:0<κ)(hg:3 ≤ g) :
    1 ≤ fixedRetainedTheta κ n ∧
      (fixedRetainedTheta κ n)⁻¹ ≤ exp (-κ*(n:ℝ)*(n+1:ℝ)/(2*g)) := by
  let A:ℝ:=κ*(n:ℝ)*(n+1:ℝ)
  have hA:0 ≤ A:=by dsimp [A];positivity
  have hg1:(1:ℝ) ≤ g:=by exact_mod_cast (show 1 ≤ g by omega)
  have hg0:(0:ℝ)<g:=by linarith
  refine ⟨one_le_exp hA,?_⟩
  rw [fixedRetainedTheta,←exp_neg]
  apply exp_le_exp.mpr
  have hm:A ≤ A*(2*g):=le_mul_of_one_le_right hA (by linarith)
  have hh:-A ≤ -A/(2*g):=(le_div_iff₀ (by positivity)).mpr (by nlinarith)
  convert hh using 1; dsimp [A]; ring

lemma polynomial_deep_to_inverse (K a g:ℝ)(q r:ℕ)(hg:0<g)
    (hdecay:K*g^(q+r)*exp (-a*g) ≤ 1) :
    K*g^q*exp (-a*g) ≤ 1/g^r := by
  apply (le_div_iff₀ (pow_pos hg r)).mpr
  calc
    _ = K*g^(q+r)*exp (-a*g):=by rw [pow_add];ring
    _ ≤ _:=hdecay

lemma carrier_deep_from_binomial_exp (A a:ℝ)(g N b J:ℕ)(hA:0 ≤ A)(ha:0 ≤ a)
    (hg:1 ≤ g)(hNg:g ≤ N)(hN:N ≤ 3*g)
    (hchoose:exp (a*(N:ℝ)) ≤ (Nat.choose N J:ℝ)) :
    A*(N+1:ℝ)^(2*b)/(Nat.choose N J:ℝ) ≤
      (A*4^(2*b))*(g:ℝ)^(2*b)*exp (-a*g) := by
  have hgR:(1:ℝ) ≤ g:=by exact_mod_cast hg
  have hNgR:(g:ℝ) ≤ N:=by exact_mod_cast hNg
  have hNR:(N:ℝ) ≤ 3*g:=by exact_mod_cast hN
  have hlen:(N+1:ℝ) ≤ 4*g:=by linarith
  have hpow:(N+1:ℝ)^(2*b) ≤ (4*(g:ℝ))^(2*b):=pow_le_pow_left₀ (by positivity) hlen _
  have he:exp (-a*(N:ℝ)) ≤ exp (-a*g):=exp_le_exp.mpr (by nlinarith)
  calc
    _ ≤ A*(N+1:ℝ)^(2*b)/exp (a*(N:ℝ)):=
      div_le_div_of_nonneg_left (by positivity) (exp_pos _) hchoose
    _ = A*(N+1:ℝ)^(2*b)*exp (-a*(N:ℝ)):=by
      rw [div_eq_mul_inv,←exp_neg]
      congr 1
      congr 1
      ring
    _ ≤ A*(4*(g:ℝ))^(2*b)*exp (-a*g):=mul_le_mul
      (mul_le_mul_of_nonneg_left hpow hA) he (exp_pos _).le (by positivity)
    _ = _:=by rw [mul_pow];ring

lemma linear_deep_from_binomial_exp (A a:ℝ)(g N J:ℕ)(hA:0 ≤ A)(ha:0 ≤ a)
    (hg:1 ≤ g)(hNg:g ≤ N)(hchoose:exp (a*(N:ℝ)) ≤ (Nat.choose N J:ℝ)) :
    A*(g+1:ℝ)/(Nat.choose N J:ℝ) ≤ (2*A)*(g:ℝ)*exp (-a*g) := by
  have hgR:(1:ℝ) ≤ g:=by exact_mod_cast hg
  have hNgR:(g:ℝ) ≤ N:=by exact_mod_cast hNg
  have hlen:(g+1:ℝ) ≤ 2*g:=by linarith
  have he:exp (-a*(N:ℝ)) ≤ exp (-a*g):=exp_le_exp.mpr (by nlinarith)
  calc
    _ ≤ A*(g+1:ℝ)/exp (a*(N:ℝ)):=div_le_div_of_nonneg_left (by positivity) (exp_pos _) hchoose
    _ = A*(g+1:ℝ)*exp (-a*(N:ℝ)):=by
      rw [div_eq_mul_inv,←exp_neg]
      congr 1
      congr 1
      ring
    _ ≤ A*(2*(g:ℝ))*exp (-a*g):=mul_le_mul
      (mul_le_mul_of_nonneg_left hlen hA) he (exp_pos _).le (by positivity)
    _ = _:=by ring

end WP.V5.Spectral.CoefficientIdentification
