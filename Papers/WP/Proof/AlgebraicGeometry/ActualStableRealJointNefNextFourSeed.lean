import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextValidThree
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextKdVBbound

/-! Low-degree inputs for the genus-four difference equations. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open Progression

open WP.External
variable (P : PsiTheory)

local notation "ρ" => (Real.pi ^ 2 / 2)

theorem low_K_vals :
    realCoeff (barK 0) 0 = 1 ∧ realCoeff (barK 0) 1 = -ρ / 3 ∧
    realCoeff (barK 0) 2 = ρ ^ 2 / 30 ∧ realCoeff (barK 0) 3 = -ρ ^ 3 / 630 ∧
    realCoeff (barK 0) 4 = ρ ^ 4 / 22680 ∧ realCoeff (barK 0) 5 = -ρ ^ 5 / 1247400 ∧
    realCoeff (barK 0) 6 = ρ ^ 6 / 97297200 ∧ realCoeff (barK 0) 7 = -ρ ^ 7 / 10216206000 := by
  norm_num [← Bessel.K_base,Bessel.K_coeff,oddFactorial,Finset.prod_range_succ,Nat.factorial]
  repeat' constructor
  all_goals ring

theorem low_pair_excess {g i j : ℕ} (ht : 3 * g ≤ i + j) : normalized P g [i,j] 0 = 0 := by
  by_cases hg : g = 0
  · subst g
    exact normalized_unstable P 0 _ _ (by simp [Stable])
  exact normalized_excess P _ _ _ (by simp [dimension]; omega)

theorem low_pair_swap (g i j : ℕ) (_h : j < i) :
    normalized P g [i,j] 0 = normalized P g [j,i] 0 :=
  normalized_perm P _ (List.Perm.swap _ _ []) _

theorem low_zero_proj {g : ℕ} (hg : 1 ≤ g) :
    F g (fun j => normalized P g [0,j] 0) 0 = 0 := by
  have he : (fun j => normalized P g [0,j] 0) = fun j => normalized P g [j,0] 0 :=
    funext fun j => normalized_perm P _ (List.Perm.swap _ _ []) _
  rw [he,projected_descendant P (h := g) (g := g) [0] 0 (by simp [complexity]; omega)
    (by simp [dimension]) (by simp [dimension])]
  norm_num [normalizedChildren_as_normInt,normInt]

theorem low_q_one :
    q P 1 0 = ρ / 24 ∧ q P 1 1 = 1 / 8 := by
  have hc : (0 : ℝ) ∈ Set.Icc 0 y₀ := ⟨le_rfl, y₀_pos.le⟩
  have hX : (iteratedDeriv 2 X 0).re = -1 := by
    rw [iteratedDeriv_X_zero_re 2 (by norm_num)]
    norm_num
  rw [q,q,(initial_amplitudes P 0 hc).2.2,theta_one 0 ⟨le_rfl,y₀_pos⟩,
    Complex.ofReal_zero,hX,r_zero_parameter,a_zero]
  exact ⟨by ring,(initial_amplitudes P 0 hc).2.1⟩

theorem low_q_two :
    q P 2 0 = 29/3072 * ρ ^ 4 ∧ q P 2 1 = 169/3840 * ρ ^ 3 ∧
    q P 2 2 = 139/768 * ρ ^ 2 ∧ q P 2 3 = 203/384 * ρ ∧ q P 2 4 = 105/128 ∧
    normalized P 2 [2,2] 0 = 105/16 * ρ ∧ normalized P 2 [2,3] 0 = 1015/128 := by
  refine ⟨(normalized_two_zero P).1,(normalized_two_zero P).2,?_,?_⟩
  · have h := OnePoint.weight_2 (P.psi 2)
    norm_num [psi_2_2_2_2,psi_2_2_3] at h
    rw [q,normalized_kappa_zero P 2 [2] (by decide) (by decide)]
    change ρ ^ 2 * (↑(oddFactorial 2) * 1 * OnePoint.weightedBackground (P.psi 2) 2) = _
    norm_num [show oddFactorial 2 = 15 by decide]
    linear_combination 15 * ρ ^ 2 / 2 * h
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

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
