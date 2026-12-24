import Papers.WP.Proof.Critical.SupercriticalCompetingCuts.PlanarSaddle
import Papers.WP.Proof.Critical.SupercriticalCompetingCuts.PlanarSeries
import Papers.WP.Proof.Critical.SupercriticalCompetingCuts.PositiveGenus

noncomputable section
set_option autoImplicit false
open Set Filter
open scoped Classical BigOperators Topology
namespace WP.V5.CompetingCuts
open WP WP.External WP.RandomGeometry

/-- The original stable planar side, ALL original cusp allocations, and
its exact total-length simplex majorant with reciprocal r!. -/
def planarIntegralBound (P : PsiTheory) (g n r : ℕ) (u : ℝ) : ℝ :=
  ∑ a ∈ Finset.range (n+1),
    if 3 ≤ a+r then
      (n.choose a:ℝ)*volumeModel P 0 (a+r)*volumeModel P (g-r+1) (n-a+r)/volumeModel P g n *
        Real.exp (2*Real.pi*u*(a+r-2:ℕ))*
          (2*Real.pi*u*(a+r-2:ℕ))^(2*r)/((r.factorial:ℝ)*((2*r).factorial:ℝ))
    else 0

/-- Exact exponential-moment reduction to the TRUE planar generating
series. The displayed coefficient bound is the elementary numerical premise
from planar_allocation_saddle_uniform, not a source or result field. -/
lemma planar_integral_le_generating (P : PsiTheory) (g n r : ℕ) (hr : 2 ≤ r)
    (x u s : ℝ) (hx : 0 ≤ x) (hu : 0 ≤ u) (hs : 0 < s)
    (hz : x*Real.exp (2*Real.pi*u+s) < xCritical)
    (hAlloc : ∀ a : ℕ, a ≤ n → 3 ≤ a+r →
      (n.choose a:ℝ)*volumeModel P 0 (a+r)*volumeModel P (g-r+1) (n-a+r)/volumeModel P g n ≤
        (3/(2*Real.pi^2))*realCoeff (iteratedDeriv r (Phi P 0)) a *
          x^(a+r-2)/((n:ℝ)+(r:ℝ))^(r-2)) :
    planarIntegralBound P g n r u ≤
      ((3/(2*Real.pi^2))*x^(r-2)/((n:ℝ)+(r:ℝ))^(r-2) *
        ((2*Real.pi*u/s)^(2*r)/(r.factorial:ℝ)) *
          Real.exp ((2*Real.pi*u+s)*(r-2:ℕ))) *
            markedF P 0 r (x*Real.exp (2*Real.pi*u+s)) := by
  let v : ℝ := 2*Real.pi*u+s
  let K : ℝ := (3/(2*Real.pi^2))*x^(r-2)/((n:ℝ)+(r:ℝ))^(r-2) *
    ((2*Real.pi*u/s)^(2*r)/(r.factorial:ℝ)) * Real.exp (v*(r-2:ℕ))
  have hK : 0 ≤ K := by dsimp [K];positivity
  have haNN (a : ℕ) : 0 ≤ realCoeff (iteratedDeriv r (Phi P 0)) a := by
    rw [WP.FixedGenus.derivative_coefficient_volume]
    exact div_nonneg (volumeModel_nonneg_nonempty P 0 (a+r) (by omega)) (by positivity)
  have hterm (a : ℕ) (ha : a ∈ Finset.range (n+1)) :
      (if 3 ≤ a+r then
        (n.choose a:ℝ)*volumeModel P 0 (a+r)*volumeModel P (g-r+1) (n-a+r)/volumeModel P g n *
          Real.exp (2*Real.pi*u*(a+r-2:ℕ))*
            (2*Real.pi*u*(a+r-2:ℕ))^(2*r)/((r.factorial:ℝ)*((2*r).factorial:ℝ)) else 0) ≤
      K*(realCoeff (iteratedDeriv r (Phi P 0)) a*(x*Real.exp v)^a) := by
    have hc := haNN a
    split_ifs with hst
    · have hcoef := hAlloc a (by have hh:=Finset.mem_range.mp ha;omega) hst
      have hMoment := simplex_exponential_moment (a+r-2:ℕ) u s (by positivity) hu hs r
      have hcfNN : 0 ≤ (3/(2*Real.pi^2))*realCoeff (iteratedDeriv r (Phi P 0)) a *
          x^(a+r-2)/((n:ℝ)+(r:ℝ))^(r-2) := by positivity
      have ht := mul_le_mul hcoef hMoment (by positivity) hcfNN
      have hNat : a+r-2=a+(r-2) := by omega
      have hCast : ((a+r-2:ℕ):ℝ)=(a:ℝ)+(r-2:ℕ) := by rw [hNat,Nat.cast_add]
      have he : Real.exp (v*((a+r-2:ℕ):ℝ))=
          (Real.exp v)^a*Real.exp (v*(r-2:ℕ)) := by
        rw [hCast,mul_add,Real.exp_add,show v*(a:ℝ)=(a:ℝ)*v by ring,Real.exp_nat_mul]
      convert ht using 1
      · ring
      · dsimp only [K]
        change _ = (3/(2*Real.pi^2))*realCoeff (iteratedDeriv r (Phi P 0)) a *
          x^(a+r-2)/((n:ℝ)+(r:ℝ))^(r-2) *
            ((2*Real.pi*u/s)^(2*r)/(r.factorial:ℝ)*Real.exp (v*(a+r-2:ℕ)))
        rw [he,hNat,pow_add,mul_pow]
        ring
    · positivity
  calc
    _ ≤ ∑ a ∈ Finset.range (n+1),
        K*(realCoeff (iteratedDeriv r (Phi P 0)) a*(x*Real.exp v)^a) :=
      Finset.sum_le_sum (fun a ha => hterm a ha)
    _ = K*∑ a ∈ Finset.range (n+1),
        realCoeff (iteratedDeriv r (Phi P 0)) a*(x*Real.exp v)^a := (Finset.mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (planar_derivative_partial_sum_le P r (by omega) (x*Real.exp v)
        ⟨mul_nonneg hx (Real.exp_pos _).le,hz⟩ (n+1)) hK

end WP.V5.CompetingCuts
