import Papers.WP.Proof.Coefficients.V5FixedGenusTails.PlanarTails
import Papers.WP.Proof.Coefficients.V5BoundaryGraphCoefficient.SingleMajorant

set_option autoImplicit false
noncomputable section
universe u v
namespace WP.V5.Stage1.FixedGenusTails
open Set Filter Asymptotics WP.External WP.V5.Stage1.BoundaryGraph WP.V5.Stage1.GraphCoefficient
open scoped BigOperators

/-- A genuine uniform fixed-genus boundary coefficient tail. It uses only the
proved exponential boundary majorant, not the unresolved HT factor asymptotic.
The same constant controls every length vector in the whole box and every j. -/
theorem bounded_boundary_critical_coefficients (P : PsiTheory)
    (G : WeilPeterssonGeometry.{u,v} P) (g p : ℕ) (hp : 1 ≤ p)
    (L₀ : ℝ) (hL₀ : 0 ≤ L₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : Fin p → ℝ, (∀ i, L i ∈ Icc (0 : ℝ) L₀) → ∀ j : ℕ,
      0 ≤ boundaryCoefficient P G g p L j * xCritical^j ∧
      boundaryCoefficient P G g p L j * xCritical^j ≤
        C * Real.rpow ((j : ℝ)+1) ((5*(g : ℝ)-5)/2+p-1) := by
  have _ := hL₀
  obtain ⟨C,hC,hbound⟩ := bound_of_isBigO_nat_atTop (fixed_genus_critical_coefficient_bigO P G g p)
  let E := Real.exp ((p : ℝ)*L₀/2)
  refine ⟨E*C,mul_pos (Real.exp_pos _) hC,?_⟩
  intro L hL j
  have hcoef := boundary_coefficient_sandwich P G g p hp L (fun i => (hL i).1) j
  have hjpow : 0 < xCritical^j := pow_pos Analysis.xCritical_pos_parameter _
  have hB : 0 ≤ realCoeff (iteratedDeriv p (Phi P g)) j * xCritical^j :=
    mul_nonneg ((marked_positiveJets P g p hp).coefficient_nonneg j).1 hjpow.le
  have hscale : 0 < Real.rpow ((j : ℝ)+1) ((5*(g : ℝ)-5)/2+p-1) :=
    Real.rpow_pos_of_pos (by positivity) _
  have hnum := hbound hscale.ne'
  have hnum' : realCoeff (iteratedDeriv p (Phi P g)) j * xCritical^j ≤
      C * Real.rpow ((j : ℝ)+1) ((5*(g : ℝ)-5)/2+p-1) := by
    simpa only [Real.norm_eq_abs,abs_of_nonneg hB,
      abs_of_pos hscale] using hnum
  have hbudget : boundaryBudget L ≤ E := by
    have hsum : (∑ i, L i) ≤ (p : ℝ)*L₀ := by
      calc
        _ ≤ ∑ _i : Fin p, L₀ := Finset.sum_le_sum (fun i _ => (hL i).2)
        _ = _ := by simp
    exact Real.exp_le_exp.mpr (by linarith)
  refine ⟨mul_nonneg hcoef.1 hjpow.le,?_⟩
  calc
    _ ≤ boundaryBudget L * (realCoeff (iteratedDeriv p (Phi P g)) j * xCritical^j) := by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hcoef.2.2 hjpow.le
    _ ≤ E * (realCoeff (iteratedDeriv p (Phi P g)) j * xCritical^j) :=
      mul_le_mul_of_nonneg_right hbudget hB
    _ ≤ E * (C * Real.rpow ((j : ℝ)+1) ((5*(g : ℝ)-5)/2+p-1)) :=
      mul_le_mul_of_nonneg_left hnum' (Real.exp_pos _).le
    _ = _ := by ring

/-- Both actual unstable bounded-boundary WP series converge absolutely at
critical weight, uniformly dominated for the complete fixed length box. -/
theorem planar_bounded_boundary_critical_summable (P : PsiTheory)
    (G : WeilPeterssonGeometry.{u,v} P) (p : ℕ) (hp : 1 ≤ p) (hp2 : p ≤ 2)
    (L₀ : ℝ) (hL₀ : 0 ≤ L₀) (L : Fin p → ℝ) (hL : ∀ i, L i ∈ Icc (0 : ℝ) L₀) :
    Summable (fun j : ℕ => boundaryCoefficient P G 0 p L j * xCritical^j) := by
  obtain ⟨C,_hC,hbound⟩ := bounded_boundary_critical_coefficients P G 0 p hp L₀ hL₀
  have hexp : (5*((0 : ℕ) : ℝ)-5)/2+p-1 < -1 := by
    have hpr : (p : ℝ) ≤ 2 := by exact_mod_cast hp2
    linarith
  have hs : Summable (fun j : ℕ =>
      Real.rpow ((j : ℝ)+1) ((5*((0 : ℕ) : ℝ)-5)/2+p-1)) := by
    simpa only [Real.rpow_eq_pow,Nat.cast_add,Nat.cast_one] using
      (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr hexp)
  apply Summable.of_norm_bounded (hs.mul_left C)
  intro j
  have hb := hbound L hL j
  simpa only [Real.norm_eq_abs,abs_of_nonneg hb.1] using hb.2

end WP.V5.Stage1.FixedGenusTails
