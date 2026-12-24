import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefPropExtend

/-! The genus-two base of the connected two-point bounds. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open Progression

open WP.External
variable (P : PsiTheory)
local notation "ρ" => (Real.pi ^ 2 / 2)

private theorem values_two :
    q P 2 3 = 203 / 384 * ρ ∧ q P 2 4 = 105 / 128 ∧
    normalized P 2 [2,2] 0 = 105 / 16 * ρ ∧ normalized P 2 [2,3] 0 = 1015 / 128 := by
  have h : P.psi 2 [3,2] = P.psi 2 [2,3] := P.symmetry 2 _ _ (List.Perm.swap _ _ [])
  rw [q,q,normalized_kappa_zero P 2 [3] (by decide) (by decide),
    normalized_kappa_zero P 2 [4] (by decide) (by decide),
    normalized_kappa_zero P 2 [2,2] (by decide) (by decide),
    normalized_kappa_zero P 2 [2,3] (by decide) (by decide)]
  unfold kappaPsiSum
  rw [show deficit 2 [3] = 1 by decide,show deficit 2 [4] = 0 by decide,
    show deficit 2 [2,2] = 1 by decide,show deficit 2 [2,3] = 0 by decide]
  norm_num [backgrounds_zero,backgrounds_one,
    backgroundDegrees,Fin.prod_univ_one,pure,List.finRange_succ,
    show oddFactorial 2 = 15 by decide,show oddFactorial 3 = 105 by decide,
    show oddFactorial 4 = 945 by decide,h,psi_2_4,psi_2_2_3,psi_2_2_2_2]
  constructor <;> ring

private theorem leading_two {k : ℕ} (f : ℕ → ℝ)
    (h : ∀ j, 1 < j → f (k + j) = 0) :
    F 2 f k = f k - ρ / 3 * f (k + 1) := by
  rw [F_cut (l := 1) (by decide) f h]
  norm_num [Finset.sum_range_succ,← Bessel.K_base,Bessel.K_zero,Bessel.K_coeff,
    show oddFactorial 0 = 1 by decide,show oddFactorial 1 = 3 by decide]
  ring

private theorem drift_two {k : ℕ} (hk : 3 ≤ k) :
    drift P 2 k = -(ρ / 3) * q P 2 (k + 1) := by
  have hz (j : ℕ) (hj : 1 < j) : q P 2 (k + j) = 0 := q_high P (by omega)
  rw [drift,Finset.sum_eq_single_of_mem 1 (by decide)]
  · norm_num [← Bessel.K_base,Bessel.K_coeff,show oddFactorial 0 = 1 by decide,
      show oddFactorial 1 = 3 by decide]
    ring
  intro j _ hj
  by_cases hu : j = 0
  · simp [hu]
  rw [hz j (by omega),mul_zero]

private theorem pair_two {v : ℕ} (hv : 2 ≤ v) :
    pair P 2 2 v = normalized P 2 [2,v] 0 -
      ρ / 3 * (normalized P 2 [2,v+1] 0 + normalized P 2 [3,v] 0) := by
  have hh (i j : ℕ) (ht : 5 < i + j) : normalized P 2 [i,j] 0 = 0 :=
    normalized_excess P _ _ _ (by simp [dimension]; omega)
  rw [pair,leading_two _ (by
    intro j hj
    unfold F
    exact Finset.sum_eq_zero fun r _ => mul_eq_zero_of_right _ (hh _ _ (by omega)))]
  rw [leading_two _ (fun j hj => hh _ _ (by omega)),
    leading_two _ (fun j hj => hh _ _ (by omega)),hh _ (v+1) (by omega : 5 < 2+1+(v+1))]
  ring

theorem two_G_values :
    Progression.G P 2 2 2 = Progression.W P 2 3 / 14 ∧
    Progression.G P 2 2 3 = Progression.W P 2 4 / 3 := by
  obtain ⟨a,b,c,d⟩ := values_two P
  have h : normalized P 2 [3,2] 0 = normalized P 2 [2,3] 0 :=
    normalized_perm P _ (List.Perm.swap _ _ []) _
  have hz (i j : ℕ) (ht : 5 < i + j) : normalized P 2 [i,j] 0 = 0 :=
    normalized_excess P _ _ _ (by simp [dimension]; omega)
  have he (k : ℕ) (hk : 3 ≤ k) :
      Progression.W P 2 k = q P 2 k - ρ / 3 * q P 2 (k+1) :=
    leading_two _ fun j hj => q_high P (by omega)
  norm_num [Progression.G,pair_two P (v := 2) le_rfl,pair_two P (v := 3) (by decide),
    he 3 le_rfl,he 4 (by decide),drift_two P (k := 3) le_rfl,drift_two P (k := 4) (by decide),
    hz 2 4 (by decide),hz 3 3 (by decide),h,a,b,c,d,q_high P (g := 2) (k := 5) (by decide)]
  ring

theorem two_valid : Valid P 2 := by
  intro i v hi hv ht
  have hw := Progression.W_nonneg P (g := 2) le_rfl (k := i + v - 1) (by omega)
  obtain ⟨h₂,h₃⟩ := two_G_values P
  rcases (show i = 2 ∧ v = 2 ∨ i = 2 ∧ v = 3 ∨ i = 3 ∧ v = 2 by omega) with
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · norm_num [upper,h₂] at hw ⊢
    constructor <;> linarith
  · norm_num [upper,h₃] at hw ⊢
    constructor <;> linarith
  rw [G_symm]
  norm_num [upper,h₃] at hw ⊢
  constructor <;> linarith

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
