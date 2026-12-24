import Papers.WP.Proof.Statements.V5.DenseGeometry.CuspPenalty.PositiveGenusComplete
import Papers.WP.Proof.Statements.V5.DenseGeometry.CuspPenalty.LengthSimplex
import Papers.WP.Proof.Volumes.BoundaryVolumeStableUpper

noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory
open scoped Classical BigOperators Topology
namespace WP.V5.CompetingCuts
open WP WP.V5.DenseGeometry

/-- The literal zero-boundary two-side volume prefactor and simplex/twist
majorant in the original connected-cut integral. -/
def positiveGenusIntegralBound (P : PsiTheory) (g n i j r : ℕ) (u : ℝ) : ℝ :=
  ∑ a ∈ Finset.range (n+1), (n.choose a : ℝ) *
    volumeModel P i (a+r) * volumeModel P j (n-a+r) / volumeModel P g n *
      Real.exp (2*Real.pi*u*((complexity i r:ℝ)+(a:ℝ))) *
        (2*Real.pi*u*((complexity i r:ℝ)+(a:ℝ)))^(2*r) /
          ((r.factorial:ℝ)*((2*r).factorial:ℝ))

/-- The exponential moment removes the factorial from the TRUE simplex
moment; the tilt is charged to the smaller side, never to total genus. -/
lemma simplex_exponential_moment (h u s : ℝ) (hh : 0 ≤ h)
    (hu : 0 ≤ u) (hs : 0 < s) (r : ℕ) :
    Real.exp (2*Real.pi*u*h) * (2*Real.pi*u*h)^(2*r) /
        ((r.factorial:ℝ)*((2*r).factorial:ℝ)) ≤
      (2*Real.pi*u/s)^(2*r) / (r.factorial:ℝ) * Real.exp ((2*Real.pi*u+s)*h) := by
  have he := Real.pow_div_factorial_le_exp (s*h) (mul_nonneg hs.le hh) (2*r)
  have hr : (0:ℝ) < r.factorial := by positivity
  have hscale : 0 ≤ (2*Real.pi*u/s)^(2*r)/(r.factorial:ℝ) := by positivity
  have ht := mul_le_mul_of_nonneg_left he
    (mul_nonneg hscale (Real.exp_pos (2*Real.pi*u*h)).le)
  have hEq : (2*Real.pi*u/s)^(2*r)/(r.factorial:ℝ) * Real.exp (2*Real.pi*u*h) *
      ((s*h)^(2*r)/((2*r).factorial:ℝ)) =
      Real.exp (2*Real.pi*u*h) * (2*Real.pi*u*h)^(2*r) /
        ((r.factorial:ℝ)*((2*r).factorial:ℝ)) := by
    rw [mul_pow,div_pow,mul_pow]
    field_simp
    ring
  rw [hEq] at ht
  calc
    _ ≤ _ := ht
    _ = _ := by rw [mul_assoc,←Real.exp_add];congr 2;ring

/-- The complete original cusp allocation, with ALL a=0,...,n and both
positive-genus side volumes, is controlled by the already proved literal
B_i,j,r(v). This is no new asymptotic input. -/
lemma positive_genus_integral_le_tilt (P : PsiTheory) (g n i j r : ℕ)
    (hn : 1 ≤ n) (hr : 1 ≤ r) (u s : ℝ) (hu : 0 ≤ u) (hs : 0 < s) :
    positiveGenusIntegralBound P g n i j r u ≤
      (2*Real.pi*u/s)^(2*r)/(r.factorial:ℝ) *
        (Real.exp ((2*Real.pi*u+s)*(complexity i r:ℝ)) *
          tiltedGenusAllocation P g n i j r (2*Real.pi*u+s)) := by
  let b : ℕ → ℝ := fun a => (n.choose a:ℝ)*volumeModel P i (a+r)*
    volumeModel P j (n-a+r)/volumeModel P g n
  have hb (a : ℕ) : 0 ≤ b a := by
    dsimp only [b]
    exact div_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (volumeModel_nonneg_nonempty P i (a+r) (by omega)))
      (volumeModel_nonneg_nonempty P j (n-a+r) (by omega)))
      (volumeModel_nonneg_nonempty P g n hn)
  calc
    _ ≤ ∑ a ∈ Finset.range (n+1), b a *
        ((2*Real.pi*u/s)^(2*r)/(r.factorial:ℝ) *
          Real.exp ((2*Real.pi*u+s)*((complexity i r:ℝ)+(a:ℝ)))) := by
      apply Finset.sum_le_sum
      intro a _ha
      have he := mul_le_mul_of_nonneg_left
        (simplex_exponential_moment ((complexity i r:ℝ)+(a:ℝ)) u s (by positivity) hu hs r) (hb a)
      simpa only [positiveGenusIntegralBound,b,mul_div_assoc,mul_assoc] using he
    _ = _ := by
      dsimp [tiltedGenusAllocation]
      simp_rw [mul_add,Real.exp_add]
      rw [Finset.mul_sum,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _ha
      dsimp only [b]
      ring

end WP.V5.CompetingCuts
