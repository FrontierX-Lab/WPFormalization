import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointTowerMarkedString

/-! The characteristic weighted by the number of background insertions. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Universal

open Bessel (b b_deriv picked dropOne picked_eq)
open PowerSeries

variable (P : PsiTheory) (g : ℕ)

theorem markedCusp_vanish (hg : 3 ≤ g)
    (hx : ∀ n : ℕ, mixedGap P g (1 :: List.replicate n 0) ((3*g-3)+n) = 0)
    (n : ℕ) : markedCusp P g n = 0 := by
  apply PowerSeries.ext
  intro k
  rw [map_zero]
  induction k using Nat.strong_induction_on generalizing n with
  | h k ih =>
    cases k with
    | zero => rw [coeff_zero_eq_constantCoeff,markedCusp,series_zero,hx]
    | succ k =>
      have he := ih k (Nat.lt_succ_self k) (n+1)
      rw [markedCusp_next P g hg,map_add,coeff_derivative,coeff_mul] at he
      have hz : (∑ p ∈ Finset.HasAntidiagonal.antidiagonal k,
          (PowerSeries.coeff p.1 ((((2*g-2 : ℕ) : PowerSeries ℝ) +
            ((n+1 : ℕ) : PowerSeries ℝ)) * b 0)) *
            PowerSeries.coeff p.2 (markedCusp P g n)) = 0 := by
        apply Finset.sum_eq_zero
        intro p hp
        have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
        rw [ih p.2 (by omega) n,mul_zero]
      rw [hz,add_zero] at he
      exact (mul_eq_zero.mp he).resolve_right (by positivity)

def markedTerm {m : ℕ} (l : Fin m → ℕ) : Polynomial (Polynomial ℝ) :=
  Polynomial.C (Polynomial.C ((backgroundDegrees l).length - (2 : ℝ))) * term P g l

private theorem marked_eval {m : ℕ} (hg : 3 ≤ g) :
    evalXY (∑ l ∈ backgrounds m, markedTerm P g l) = PowerSeries.X ^ m *
      (series P g [1] m - C (2 * (g : ℝ)) * series P g [] m) := by
  rw [map_sum,series,series,Finset.mul_sum,← Finset.sum_sub_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l hl
  have he : signed P g ([1] ++ backgroundDegrees l) =
      (2 * (g : ℝ) - 2 + (backgroundDegrees l).length) * signed P g (backgroundDegrees l) := by
    unfold signed
    rw [List.cons_append,List.nil_append,List.map_cons]
    change defect P g (1 :: _) = _
    rw [defect_one P g _ (by unfold Stable; omega),List.length_map]
  rw [markedTerm,term,map_mul,evalXY_C_C,map_mul,evalXY_C_C,map_prod]
  have hw : (∏ i, evalXY (atomPoly i.val (l i))) = PowerSeries.X ^ m * Bessel.weight l := by
    rw [weight_scaled hl]
    apply Finset.prod_congr rfl
    intro i _
    rw [atomPoly,map_mul,evalXY_C_C,map_pow,eval_kernel,scaledAtom,mul_comm]
  rw [hw,he,List.nil_append]
  simp only [map_mul,map_add,map_sub,map_ofNat,map_natCast]
  ring

theorem marked_cancel (hg : 3 ≤ g)
    (hx : ∀ n : ℕ, mixedGap P g (1 :: List.replicate n 0) ((3*g-3)+n) = 0) :
    ∑ l ∈ backgrounds (3*g-3), markedTerm P g l = 0 := by
  have h₀ : series P g [] (3*g-3) = 0 := cusp_vanish P g hg 0
  have h₁ : series P g [1] (3*g-3) = 0 := markedCusp_vanish P g hg hx 0
  apply eval_injective
  rw [marked_eval P g hg,h₀,h₁,mul_zero,sub_zero,mul_zero,map_zero]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Universal
