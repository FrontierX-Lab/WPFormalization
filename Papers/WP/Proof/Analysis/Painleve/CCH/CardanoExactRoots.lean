import Papers.WP.Proof.Analysis.Painleve.CCH.CardanoRootLabels
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Tactic.ComputeDegree

/-! Complete factorization and simple geometric labels for the original cubic. -/
noncomputable section
namespace WP.Analysis.PainleveCardano
open Complex Polynomial PainleveNativeElliptic
open scoped BigOperators

def nativeRootPolynomial (s : ℂ) : Polynomial ℂ :=
  Polynomial.X ^ 3 + (3 : Polynomial ℂ) * Polynomial.X ^ 2 + C (3 * s)

lemma nativeRootPolynomial_eval (u s : ℂ) :
    (nativeRootPolynomial s).eval u = 3 * nativeCubic u s := by
  simp only [nativeRootPolynomial, eval_add, eval_pow, eval_X, eval_mul, eval_ofNat,
    eval_C, nativeCubic]
  ring

lemma nativeRootPolynomial_monic (s : ℂ) : (nativeRootPolynomial s).Monic := by
  rw [nativeRootPolynomial, add_assoc]
  apply monic_X_pow_add
  compute_degree!

lemma nativeRootPolynomial_natDegree_le (s : ℂ) : (nativeRootPolynomial s).natDegree ≤ 3 := by
  unfold nativeRootPolynomial
  compute_degree!

lemma nativeRootPolynomial_factor {s : ℂ} (hs : s ∈ upperParameterDomain) :
    nativeRootPolynomial s = ∏ k : Fin 3, (Polynomial.X - C (cardanoRoot k s)) := by
  have hm : (∏ k : Fin 3, (Polynomial.X - C (cardanoRoot k s))).Monic :=
    monic_prod_of_monic _ _ (fun _ _ ↦ monic_X_sub_C _)
  have hd : (∏ k : Fin 3, (Polynomial.X - C (cardanoRoot k s))) ∣ nativeRootPolynomial s := by
    apply Fintype.prod_dvd_of_coprime (pairwise_coprime_X_sub_C (cardanoRoots_injective hs))
    intro k
    apply dvd_iff_isRoot.mpr
    change (nativeRootPolynomial s).eval (cardanoRoot k s) = 0
    rw [nativeRootPolynomial_eval, cardanoRoot_equation k hs, mul_zero]
  have hn : (∏ k : Fin 3, (Polynomial.X - C (cardanoRoot k s))).natDegree = 3 := by
    rw [natDegree_prod Finset.univ (fun k : Fin 3 ↦ Polynomial.X - C (cardanoRoot k s))
      (fun _ _ ↦ X_sub_C_ne_zero _)]
    simp
  apply eq_of_monic_of_dvd_of_natDegree_le hm (nativeRootPolynomial_monic s) hd
  rw [hn]
  exact nativeRootPolynomial_natDegree_le s

/-- No unlisted roots of the unchanged native cubic. -/
lemma nativeCubic_eq_zero_iff {s : ℂ} (hs : s ∈ upperParameterDomain) (u : ℂ) :
    nativeCubic u s = 0 ↔ ∃ k : Fin 3, u = cardanoRoot k s := by
  have he : nativeCubic u s = 0 ↔ (nativeRootPolynomial s).eval u = 0 := by
    rw [nativeRootPolynomial_eval]
    exact (mul_eq_zero_iff_left (by norm_num : (3 : ℂ) ≠ 0)).symm
  rw [he, nativeRootPolynomial_factor hs, eval_prod]
  classical
  simp only [eval_sub, eval_X, eval_C, Finset.prod_eq_zero_iff, Finset.mem_univ,
    true_and, sub_eq_zero]

lemma nativeRootPolynomial_roots {s : ℂ} (hs : s ∈ upperParameterDomain) :
    (nativeRootPolynomial s).roots =
      Finset.univ.val.map (fun k : Fin 3 ↦ cardanoRoot k s) := by
  classical
  rw [nativeRootPolynomial_factor hs, roots_prod]
  · simp
  · exact (monic_prod_of_monic _ _ (fun _ _ ↦ monic_X_sub_C _)).ne_zero

lemma nativeRootPolynomial_simple {s : ℂ} (hs : s ∈ upperParameterDomain) (k : Fin 3) :
    (nativeRootPolynomial s).rootMultiplicity (cardanoRoot k s) = 1 := by
  classical
  rw [← count_roots, nativeRootPolynomial_roots hs,
    Multiset.count_map_eq_count' _ _ (cardanoRoots_injective hs)]
  simp

lemma nativeRoot1_unique {s : ℂ} (hs : s ∈ upperParameterDomain) (u : ℂ) :
    nativeCubic u s = 0 ∧ u.im < 0 ∧ u.re < -2 ↔ u = nativeRoot1 s := by
  constructor
  · rintro ⟨hu, hi, hr⟩
    obtain ⟨k, rfl⟩ := (nativeCubic_eq_zero_iff hs u).mp hu
    fin_cases k
    · have h := (cardanoRoot_zero_location hs).1
      norm_num at hi hr
      linarith
    · have h := cardanoRoot_one_location hs
      norm_num at hi hr
      linarith
    · rfl
  · rintro rfl
    exact ⟨cardanoRoot_equation 2 hs, (cardanoRoot_two_location hs).2,
      (cardanoRoot_two_location hs).1⟩

lemma nativeRoot2_unique {s : ℂ} (hs : s ∈ upperParameterDomain) (u : ℂ) :
    nativeCubic u s = 0 ∧ 0 < u.im ↔ u = nativeRoot2 s := by
  constructor
  · rintro ⟨hu, hi⟩
    obtain ⟨k, rfl⟩ := (nativeCubic_eq_zero_iff hs u).mp hu
    fin_cases k
    · have h := (cardanoRoot_zero_location hs).2
      norm_num at hi
      linarith
    · rfl
    · have h := (cardanoRoot_two_location hs).2
      norm_num at hi
      linarith
  · rintro rfl
    exact ⟨cardanoRoot_equation 1 hs, cardanoRoot_one_location hs⟩

lemma nativeRoot3_unique {s : ℂ} (hs : s ∈ upperParameterDomain) (u : ℂ) :
    nativeCubic u s = 0 ∧ u.im < 0 ∧ 0 < u.re ↔ u = nativeRoot3 s := by
  constructor
  · rintro ⟨hu, hi, hr⟩
    obtain ⟨k, rfl⟩ := (nativeCubic_eq_zero_iff hs u).mp hu
    fin_cases k
    · rfl
    · have h := cardanoRoot_one_location hs
      norm_num at hi hr
      linarith
    · have h := (cardanoRoot_two_location hs).1
      norm_num at hi hr
      linarith
  · rintro rfl
    exact ⟨cardanoRoot_equation 0 hs, (cardanoRoot_zero_location hs).2,
      (cardanoRoot_zero_location hs).1⟩

/-- A genuine bound for all roots in the original radius-21/4 domain. -/
lemma nativeCubic_root_norm_lt_six {s u : ℂ} (hs : ‖s‖ < 21 / 4)
    (hu : nativeCubic u s = 0) : ‖u‖ < 6 := by
  have he : u ^ 2 * (u + 3) = -3 * s := by
    dsimp only [nativeCubic] at hu
    linear_combination 3 * hu
  have hn := congrArg norm he
  norm_num only [norm_mul, norm_pow, norm_neg, norm_ofNat] at hn
  have ht : ‖u‖ ≤ ‖u + 3‖ + 3 := by
    have hh := norm_sub_le (u + 3) (3 : ℂ)
    norm_num at hh
    simpa using hh
  by_contra! h
  have hnorm := norm_nonneg (u + 3)
  have hu2 : 36 ≤ ‖u‖ ^ 2 := by nlinarith
  have hu3 : 3 ≤ ‖u + 3‖ := by linarith
  have hprod : 108 ≤ ‖u‖ ^ 2 * ‖u + 3‖ := by
    nlinarith [mul_le_mul hu2 hu3 (by norm_num : (0 : ℝ) ≤ 3) (by positivity : 0 ≤ ‖u‖ ^ 2)]
  nlinarith

end WP.Analysis.PainleveCardano
