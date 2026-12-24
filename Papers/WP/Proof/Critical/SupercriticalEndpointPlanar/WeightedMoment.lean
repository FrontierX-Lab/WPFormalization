import Papers.WP.Proof.Critical.SupercriticalCompetingCuts.PlanarMoment

/-! Weighted planar exponential-moment reduction with the source cusp and
boundary allocation unchanged. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.EndpointPlanar
open Set WP.V5.CompetingCuts
open scoped Classical BigOperators

/-- The planar moment reduction with the numerical prefactor kept outside
all cusp allocations. Here it will carry the actual genus exchange factor. -/
theorem planar_weighted_integral_le_generating (P : PsiTheory) (g n r : ℕ)
    (hr : 2 ≤ r) (x u s W : ℝ) (hx : 0 ≤ x) (hu : 0 ≤ u) (hs : 0 < s) (hW : 0 ≤ W)
    (hz : x*Real.exp (2*Real.pi*u+s) < xCritical)
    (hAlloc : ∀ a : ℕ, a ≤ n → 3 ≤ a+r →
      (n.choose a:ℝ)*volumeModel P 0 (a+r)*volumeModel P (g-r+1) (n-a+r)/volumeModel P g n ≤
        W*realCoeff (iteratedDeriv r (Phi P 0)) a *
          x^(a+r-2)/((n:ℝ)+(r:ℝ))^(r-2)) :
    let z := x*Real.exp (2*Real.pi*u+s)
    planarIntegralBound P g n r u ≤
      (W*(z/((n:ℝ)+(r:ℝ)))^(r-2) * ((2*Real.pi*u/s)^(2*r)/(r.factorial:ℝ))) *
        markedF P 0 r z := by
  dsimp only
  let v : ℝ := 2*Real.pi*u+s
  let z : ℝ := x*Real.exp v
  let C : ℝ := W*(z/((n:ℝ)+(r:ℝ)))^(r-2)*((2*Real.pi*u/s)^(2*r)/(r.factorial:ℝ))
  have hz0 : 0 ≤ z := mul_nonneg hx (Real.exp_pos _).le
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have haNN (a : ℕ) : 0 ≤ realCoeff (iteratedDeriv r (Phi P 0)) a := by
    rw [WP.FixedGenus.derivative_coefficient_volume]
    exact div_nonneg (volumeModel_nonneg_nonempty P 0 (a+r) (by omega)) (by positivity)
  have hterm (a : ℕ) (ha : a ∈ Finset.range (n+1)) :
      (if 3 ≤ a+r then
        (n.choose a:ℝ)*volumeModel P 0 (a+r)*volumeModel P (g-r+1) (n-a+r)/volumeModel P g n *
          Real.exp (2*Real.pi*u*(a+r-2:ℕ))*
          (2*Real.pi*u*(a+r-2:ℕ))^(2*r)/((r.factorial:ℝ)*((2*r).factorial:ℝ)) else 0) ≤
      C*(realCoeff (iteratedDeriv r (Phi P 0)) a*z^a) := by
    have hc := haNN a
    split_ifs with hst
    · have hcoef := hAlloc a (by have hh:=Finset.mem_range.mp ha;omega) hst
      have hmoment := simplex_exponential_moment (a+r-2:ℕ) u s (by positivity) hu hs r
      have hcf : 0 ≤ W*realCoeff (iteratedDeriv r (Phi P 0)) a *
          x^(a+r-2)/((n:ℝ)+(r:ℝ))^(r-2) := by positivity
      have ht := mul_le_mul hcoef hmoment (by positivity) hcf
      have hNat : a+r-2=a+(r-2) := by omega
      have hcast : ((a+r-2:ℕ):ℝ)=(a:ℝ)+(r-2:ℕ) := by rw [hNat,Nat.cast_add]
      have he : Real.exp (v*((a+r-2:ℕ):ℝ))=
          (Real.exp v)^a*(Real.exp v)^(r-2) := by
        rw [hcast,mul_add,Real.exp_add,← Real.exp_nat_mul,← Real.exp_nat_mul]
        congr 2 <;> ring
      convert ht using 1
      · ring
      · dsimp only [C,z]
        change _ = W*realCoeff (iteratedDeriv r (Phi P 0)) a *
          x^(a+r-2)/((n:ℝ)+(r:ℝ))^(r-2) *
            ((2*Real.pi*u/s)^(2*r)/(r.factorial:ℝ)*Real.exp (v*(a+r-2:ℕ)))
        rw [he,hNat,pow_add,div_pow,mul_pow,mul_pow]
        ring
    · positivity
  calc
    _ ≤ ∑ a ∈ Finset.range (n+1), C*(realCoeff (iteratedDeriv r (Phi P 0)) a*z^a) :=
      Finset.sum_le_sum (fun a ha => hterm a ha)
    _ = C*∑ a ∈ Finset.range (n+1), realCoeff (iteratedDeriv r (Phi P 0)) a*z^a :=
      (Finset.mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (planar_derivative_partial_sum_le P r (by omega) z ⟨hz0,hz⟩ (n+1)) hC

end WP.V5.EndpointPlanar
