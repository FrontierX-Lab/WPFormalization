import Papers.WP.Proof.Coefficients.V5DenseCapRoot.MassControl

set_option autoImplicit false
noncomputable section
namespace WP.V5.Stage1.CapRoot
open Set Filter WP.RandomGeometry WP.V5.DenseGeometry WP.V5.DenseShifts
open WP.V5.Stage1.SignedParentShift
open scoped Topology BigOperators

/-- The literal normalized root coefficient after a cap of total degree j.
Outside the finite Cauchy range its contribution is exactly zero. -/
def rootCoefficientTerm (P : PsiTheory) (g n a0 c j : ℕ) : ℝ :=
  if j ≤ n-a0 then
    realCoeff (iteratedDeriv c (Phi P g)) (n-a0-j) /
      ((n : ℝ)^(c-1) * primitiveSaddleX g n ^ ((a0 : ℤ)+(j : ℤ)-(c : ℤ)) *
        realCoeff (iteratedDeriv 1 (Phi P g)) (n-1))
  else 0

theorem root_term_one_mass (P : PsiTheory) (g n a0 j : ℕ)
    (hg : 1 ≤ g) (hn : 2 ≤ n) (ha0 : a0 ≤ n) (hj : j ≤ n-a0) :
    rootCoefficientTerm P g n a0 1 j = parentMassRatio P g n (n-a0-j) := by
  have hx := (general_planar_saddle_mem g n hg hn).1.ne'
  have hi : (((n-1 : ℕ) : ℤ)-((n-a0-j : ℕ) : ℤ)) = (a0 : ℤ)+(j : ℤ)-1 := by omega
  have hp : primitiveSaddleX g n ^ ((a0 : ℤ)+(j : ℤ)-1) =
      primitiveSaddleX g n ^ (n-1) / primitiveSaddleX g n ^ (n-a0-j) := by
    rw [← hi,zpow_sub₀ hx,zpow_natCast,zpow_natCast]
  simp only [rootCoefficientTerm,hj,ite_true,Nat.sub_self,pow_zero,one_mul,Nat.cast_one]
  rw [hp,parentMassRatio]
  field_simp

theorem root_term_two_mass (P : PsiTheory) (g n a0 j : ℕ)
    (hg : 1 ≤ g) (hn : 2 ≤ n) (ha0 : a0 ≤ n) (hj : j ≤ n-a0) :
    rootCoefficientTerm P g n a0 2 j =
      (((n-a0-j : ℕ) : ℝ)+1)/(n : ℝ)*parentMassRatio P g n (n-a0-j+1) := by
  have hx := (general_planar_saddle_mem g n hg hn).1.ne'
  have hi : (((n-1 : ℕ) : ℤ)-((n-a0-j+1 : ℕ) : ℤ)) = (a0 : ℤ)+(j : ℤ)-2 := by omega
  have hp : primitiveSaddleX g n ^ ((a0 : ℤ)+(j : ℤ)-2) =
      primitiveSaddleX g n ^ (n-1) / primitiveSaddleX g n ^ (n-a0-j+1) := by
    rw [← hi,zpow_sub₀ hx,zpow_natCast,zpow_natCast]
  simp only [rootCoefficientTerm,hj,ite_true,Nat.reduceSub,pow_one,Nat.cast_ofNat]
  rw [hp,two_mark_coefficient_exact,parentMassRatio]
  field_simp

/-- Every fixed cap degree has the exact one/two-mark root limit. -/
theorem root_term_tendsto_one (P : PsiTheory) (n : ℕ → ℕ) (hn : DenseGrowth n)
    (a0 c j : ℕ) (hc : c=1 ∨ c=2) :
    Tendsto (fun g => rootCoefficientTerm P g (n g) a0 c j) atTop (𝓝 1) := by
  rcases hc with rfl | rfl
  · apply (one_mark_root_coefficient P n hn (a0+j)).congr'
    filter_upwards [(dense_cusps_tendsto n hn).eventually_ge_atTop (a0+j+1)] with g hng
    have hidx : n g-(a0+j) = n g-a0-j := by omega
    simp only [rootCoefficientTerm,show j≤n g-a0 by omega,ite_true,Nat.sub_self,pow_zero,
      one_mul,Nat.cast_add,Nat.cast_one,hidx]
  · apply (two_mark_root_coefficient P n hn (a0+j)).congr'
    filter_upwards [(dense_cusps_tendsto n hn).eventually_ge_atTop (a0+j+1)] with g hng
    have hidx : n g-(a0+j) = n g-a0-j := by omega
    simp only [rootCoefficientTerm,show j≤n g-a0 by omega,ite_true,Nat.reduceSub,pow_one,
      Nat.cast_add,Nat.cast_ofNat,hidx]

theorem root_term_uniform_bound (P : PsiTheory) (n : ℕ → ℕ) (hn : DenseGrowth n)
    (a0 c : ℕ) (hc : c=1 ∨ c=2) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ g in atTop, ∀ j : ℕ,
      0 ≤ rootCoefficientTerm P g (n g) a0 c j ∧ rootCoefficientTerm P g (n g) a0 c j ≤ K := by
  obtain ⟨K,hK,N,hbound⟩ := parent_mass_uniform_bound P
  refine ⟨2*K,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (N+a0+2),
      (dense_cusps_tendsto n hn).eventually_ge_atTop (N+a0+2)] with g hg hng
  have hg1 : 1 ≤ g := by omega
  have hn2 : 2 ≤ n g := by omega
  intro j
  by_cases hj : j ≤ n g-a0
  · rcases hc with rfl | rfl
    · rw [root_term_one_mass P g (n g) a0 j hg1 hn2 (by omega) hj]
      have hb := hbound g (n g) (by omega) (by omega) (n g-a0-j)
      exact ⟨hb.1,by linarith [hb.2]⟩
    · rw [root_term_two_mass P g (n g) a0 j hg1 hn2 (by omega) hj]
      have hb := hbound g (n g) (by omega) (by omega) (n g-a0-j+1)
      have hnr : (0 : ℝ) < n g := by exact_mod_cast (by omega : 0<n g)
      have hfac : 0 ≤ (((n g-a0-j : ℕ) : ℝ)+1)/(n g : ℝ) ∧
          (((n g-a0-j : ℕ) : ℝ)+1)/(n g : ℝ) ≤ 2 := by
        refine ⟨by positivity,(div_le_iff₀ hnr).mpr ?_⟩
        have hi : ((n g-a0-j : ℕ) : ℝ) ≤ n g := by exact_mod_cast (show n g-a0-j ≤ n g by omega)
        have h1 : (1 : ℝ) ≤ n g := by exact_mod_cast (by omega : 1≤n g)
        linarith
      exact ⟨mul_nonneg hfac.1 hb.1,mul_le_mul hfac.2 hb.2 hb.1 (by norm_num)⟩
  · simp only [rootCoefficientTerm,hj,ite_false]
    exact ⟨le_refl 0,by positivity⟩

end WP.V5.Stage1.CapRoot
