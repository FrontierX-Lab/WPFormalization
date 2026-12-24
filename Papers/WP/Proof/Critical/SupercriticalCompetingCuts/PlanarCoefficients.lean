import Papers.WP.Proof.Critical.SupercriticalCompetingCuts.PlanarElementary
import Papers.WP.Proof.Volumes.BoundaryVolumeStableUpper

noncomputable section
set_option autoImplicit false
open Set Filter
open scoped Classical BigOperators Topology
namespace WP.V5.CompetingCuts
open WP WP.External WP.RandomGeometry

/-- Exact original planar-side coefficient dictionary for arbitrary r>=2.
The source binomial cusp factor and both factorial indices are unchanged. -/
theorem planar_cusp_coefficient_identity (P : PsiTheory) (G n a r : ℕ)
    (hG : 1 ≤ G) (hn : 2 ≤ n) (ha : a ≤ n) (hr : 2 ≤ r) (hst : 3 ≤ a+r) :
    (n.choose a:ℝ)*volumeModel P 0 (a+r)*volumeModel P G (n-a+r) /
        volumeModel P G (n+2*r-2) =
      (1/(2*Real.pi^2))*realCoeff (iteratedDeriv r (Phi P 0)) a *
        (realCoeff (iteratedDeriv 1 (Phi P G)) (n-a+r-1) /
          realCoeff (iteratedDeriv 1 (Phi P G)) (n+2*r-3)) *
        ((a.factorial:ℝ)*(n.choose a:ℝ)*((n-a+r-1).factorial:ℝ) /
          ((n+2*r-3).factorial:ℝ)) := by
  have hv : volumeModel P G (n+2*r-2) ≠ 0 :=
    (diagonal_volume_pos_nonempty P G (n+2*r-2) (by omega)
      (by unfold Stable;omega)).ne'
  have hp : (2*Real.pi^2:ℝ) ≠ 0 := by positivity
  have hd : dimension G (n+2*r-2)=dimension G (n-a+r)+(a+r-2) := by
    unfold dimension
    omega
  have hshift : a+r-2=(a+r-3)+1 := by omega
  rw [WP.FixedGenus.derivative_coefficient_volume P 0 r a,
    WP.FixedGenus.derivative_coefficient_volume P G 1 (n-a+r-1),
    WP.FixedGenus.derivative_coefficient_volume P G 1 (n+2*r-3),
    show n-a+r-1+1=n-a+r by omega,
    show n+2*r-3+1=n+2*r-2 by omega,
    show dimension 0 (a+r)=a+r-3 by unfold dimension;omega,
    hd,pow_add,hshift,pow_succ]
  field_simp
  ring

/-- The original coefficient-ratio estimate and the exact rising-factorial
pairing give the planar allocation bound. The local ratio is a standard
numerical premise here, eliminated by the actual saddle theorem downstream. -/
theorem planar_cusp_allocation_le (P : PsiTheory) (G n a r : ℕ)
    (hG : 1 ≤ G) (hn : 2 ≤ n) (ha : a ≤ n) (hr : 2 ≤ r) (hst : 3 ≤ a+r)
    (x : ℝ) (hx : 0 ≤ x)
    (hRatio : realCoeff (iteratedDeriv 1 (Phi P G)) (n-a+r-1) /
        realCoeff (iteratedDeriv 1 (Phi P G)) (n+2*r-3) ≤ 3*x^(a+r-2)) :
    (n.choose a:ℝ)*volumeModel P 0 (a+r)*volumeModel P G (n-a+r) /
        volumeModel P G (n+2*r-2) ≤
      (3/(2*Real.pi^2))*realCoeff (iteratedDeriv r (Phi P 0)) a *
        x^(a+r-2)/((n:ℝ)+(r:ℝ))^(r-2) := by
  have hc : 0 ≤ realCoeff (iteratedDeriv r (Phi P 0)) a := by
    rw [WP.FixedGenus.derivative_coefficient_volume]
    exact div_nonneg (volumeModel_nonneg_nonempty P 0 (a+r) (by omega)) (by positivity)
  have hf := planar_factorial_quotient_bound n a r ha hr
  have hfac : 0 < (a.factorial:ℝ) := by positivity
  have hFactor : (a.factorial:ℝ)*(n.choose a:ℝ)*((n-a+r-1).factorial:ℝ) /
      ((n+2*r-3).factorial:ℝ) ≤ 1/((n:ℝ)+(r:ℝ))^(r-2) := by
    have ht := mul_le_mul_of_nonneg_left hf hfac.le
    convert ht using 1 <;> field_simp
  have hNN : 0 ≤ (a.factorial:ℝ)*(n.choose a:ℝ)*((n-a+r-1).factorial:ℝ) /
      ((n+2*r-3).factorial:ℝ) := by positivity
  rw [planar_cusp_coefficient_identity P G n a r hG hn ha hr hst]
  calc
    _ ≤ (1/(2*Real.pi^2))*realCoeff (iteratedDeriv r (Phi P 0)) a *
        (3*x^(a+r-2)) * (1/((n:ℝ)+(r:ℝ))^(r-2)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hRatio (by positivity)) hFactor hNN (by positivity)
    _ = _ := by ring

end WP.V5.CompetingCuts
