import Papers.WP.Proof.Coefficients.V5FixedGenusTails.Numerical
import Mathlib.Analysis.PSeries

set_option autoImplicit false
noncomputable section
universe u v
namespace WP.V5.Stage1.FixedGenusTails
open Filter Asymptotics WP.External
open scoped Topology

/-- The source's two genuinely unstable cap series have critical coefficient
exponents -5/2 and -3/2, with the same genus-zero constant and exact xc shifts. -/
theorem planar_unstable_coefficient_asymptotics (P : PsiTheory)
    (G : WeilPeterssonGeometry.{u,v} P) :
    ∃ B : ℝ, 0 < B ∧
      Tendsto (fun j : ℕ => realCoeff (iteratedDeriv 1 (Phi P 0)) j * xCritical^j /
        Real.rpow ((j : ℝ)+1) (-5/2 : ℝ)) atTop (𝓝 (B/xCritical)) ∧
      Tendsto (fun j : ℕ => realCoeff (iteratedDeriv 2 (Phi P 0)) j * xCritical^j /
        Real.rpow ((j : ℝ)+1) (-3/2 : ℝ)) atTop (𝓝 (B/xCritical^2)) := by
  obtain ⟨B,hB,hlimit⟩ := numerical_all_markings_common_constant P G 0
  refine ⟨B,hB,?_,?_⟩
  · convert hlimit 1 using 1 <;> norm_num
  · convert hlimit 2 using 1
    norm_num

lemma fixed_genus_critical_coefficient_bigO (P : PsiTheory)
    (G : WeilPeterssonGeometry.{u,v} P) (g p : ℕ) :
    (fun j : ℕ => realCoeff (iteratedDeriv p (Phi P g)) j * xCritical^j)
      =O[atTop] (fun j : ℕ => Real.rpow ((j : ℝ)+1) ((5*(g : ℝ)-5)/2+p-1)) := by
  obtain ⟨B,_hB,hlimit⟩ := numerical_all_markings_common_constant P G g
  apply isBigO_of_div_tendsto_nhds _ (B/xCritical^p) (hlimit p)
  exact Eventually.of_forall (fun j hj =>
    ((Real.rpow_pos_of_pos (by positivity : 0 < (j : ℝ)+1) _).ne' hj).elim)

/-- In particular both original cap series converge absolutely at critical
weight. This uses no boundary-factor asymptotic or growing-genus uniformity. -/
theorem planar_unstable_critical_summable (P : PsiTheory)
    (G : WeilPeterssonGeometry.{u,v} P) (p : ℕ) (hp : p ≤ 2) :
    Summable (fun j : ℕ => realCoeff (iteratedDeriv p (Phi P 0)) j * xCritical^j) := by
  have hexp : (5*((0 : ℕ) : ℝ)-5)/2+p-1 < -1 := by
    have hpr : (p : ℝ) ≤ 2 := by exact_mod_cast hp
    linarith
  have hs := (Real.summable_nat_rpow.mpr hexp)
  have hshift : Summable (fun j : ℕ =>
      Real.rpow ((j : ℝ)+1) ((5*((0 : ℕ) : ℝ)-5)/2+p-1)) := by
    simpa only [Real.rpow_eq_pow,Nat.cast_add,Nat.cast_one] using
      (summable_nat_add_iff 1).mpr hs
  exact summable_of_isBigO_nat hshift (fixed_genus_critical_coefficient_bigO P G 0 p)

end WP.V5.Stage1.FixedGenusTails
