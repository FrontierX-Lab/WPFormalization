import Papers.WP.Proof.Marked.LinearBoundaryAdjacent
import Papers.WP.Proof.Marked.FirstDegreeProof

/-! The actual order-two profile remainder in the linear marking window.
The model coefficient is the original first coefficient of the hierarchy. -/

noncomputable section
namespace WP
open Set

private theorem positive_degree_count_le_sum (d : List ℕ) :
    (d.filter (fun k => 0 < k)).length ≤ d.sum := by
  induction d with
  | nil => simp
  | cons k d ih =>
    by_cases hk : 0 < k
    · simp only [List.filter_cons, hk, decide_true, ite_true, List.length_cons, List.sum_cons]
      omega
    · simp [hk]
      omega

private theorem degree_correction_linear_bound (A T M D p q B : ℝ)
    (hB : 1 ≤ B) (hA : A ∈ Icc 0 B) (hT : T ∈ Icc 0 B) (hM : M ∈ Icc 0 B)
    (hD : 0 ≤ D) (hp : 0 ≤ p) (hq : q ∈ Icc 0 p) (hqD : q ≤ D) :
    |A*(T*(D^2+(p-4)*D)+2*M*D+q*(q+5-2*p)/2)| ≤
      B*(5*B+2)*(p+2)*(D+1)^2 := by
  let F := (D+1)^2
  let K := p+2
  have hK : 2 ≤ K := le_add_of_nonneg_left hp
  have hK1 : 1 ≤ K := by linarith
  have hK0 : 0 ≤ K := by linarith
  have hB0 : 0 ≤ B := by linarith
  have hF : D ≤ F := by unfold F; nlinarith only [hD,sq_nonneg D]
  have hF0 : 0 ≤ F := sq_nonneg _
  have hD2 : D^2 ≤ F := by unfold F; nlinarith only [hD]
  have hB1 : |p-4| ≤ 2*K := by
    apply abs_le.mpr
    unfold K
    constructor <;> linarith
  have hp1 : |D^2+(p-4)*D| ≤ 3*K*F := by
    calc
      _ ≤ |D^2|+|(p-4)*D| := abs_add_le _ _
      _ = D^2 + |p-4| * D := by rw [abs_of_nonneg (sq_nonneg D), abs_mul, abs_of_nonneg hD]
      _ ≤ F+2*K*F := add_le_add hD2 (mul_le_mul hB1 hF hD (by positivity))
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right hK1 hF0]
  have hp2 : |q+5-2*p| ≤ 4*K := by
    have hq0 := hq.1
    have hqp := hq.2
    apply abs_le.mpr
    unfold K
    constructor <;> linarith
  have hqBound : |q*(q+5-2*p)/2| ≤ 2*K*F := by
    rw [abs_div, abs_mul, abs_of_nonneg hq.1, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact (div_le_div_of_nonneg_right (mul_le_mul (hqD.trans hF) hp2 (abs_nonneg _)
      hF0) (by norm_num)).trans_eq (by ring)
  have hMom : |2*M*D| ≤ 2*B*(K*F) := by
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) hM.1) hD)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hM.2 (by norm_num))
      (hF.trans (le_mul_of_one_le_left hF0 hK1)) hD (by positivity)
  have hTheta : |T*(D^2+(p-4)*D)| ≤ B*(3*K*F) := by
    rw [abs_mul, abs_of_nonneg hT.1]
    exact mul_le_mul hT.2 hp1 (abs_nonneg _) hB0
  rw [abs_mul,abs_of_nonneg hA.1]
  calc
    _ ≤ B*(|T*(D^2+(p-4)*D)|+|2*M*D|+|q*(q+5-2*p)/2|) := by
      apply (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans
        (add_le_add (abs_add_le _ _) le_rfl)) hA.1).trans
      exact mul_le_mul_of_nonneg_right hA.2 (by positivity)
    _ ≤ B*(B*(3*K*F)+2*B*(K*F)+2*K*F) := mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add hTheta hMom) hqBound) hB0
    _ = _ := by unfold F K; ring

private theorem degree_correction_kernel_uniform : ∃ B : ℝ, 1 ≤ B ∧
    ∀ Y ∈ Icc (0:ℝ) y₀, A Y ∈ Icc 0 B ∧ Theta Y ∈ Icc 0 B ∧ moment₁ Y ∈ Icc 0 B := by
  obtain ⟨Ba,hBa,hAb⟩ := genusExtension_A_uniform_upper
  obtain ⟨M,hM⟩ := uniform_kernel_moments.2 1
  let B : ℝ := max 1 (max Ba M)
  have hB : 1 ≤ B := le_max_left _ _
  refine ⟨B,hB,?_⟩
  intro Y hY
  have hMA : M ≤ B := (le_max_right Ba M).trans (le_max_right _ _)
  have hBA : Ba ≤ B := (le_max_left Ba M).trans (le_max_right _ _)
  have hA0 : 0 ≤ A Y := (div_pos (Analysis.barH_one_re_pos Y hY) (by norm_num : (0:ℝ)<3)).le
  have hAb' : A Y ≤ B := (hAb Y hY).trans hBA
  have hw := (Analysis.weight_hasSum_at_one Y hY).summable
  have hm := (Analysis.weight_first_moment_hasSum_at_one Y hY).summable
  have hsource := hM Y hY
  simp only [pow_one] at hsource
  have hTheta : Theta Y ≤ B := by
    have hi : Theta Y ≤ ∑'l:ℕ,(1+(l:ℝ))*weight Y l := by
      apply hw.tsum_le_tsum _ hsource.1
      intro l
      simpa only [one_mul] using mul_le_mul_of_nonneg_right
        (show (1:ℝ) ≤ 1+(l:ℝ) from le_add_of_nonneg_right (Nat.cast_nonneg _))
        (weight_nonneg Y hY l)
    exact (hi.trans hsource.2).trans hMA
  have hMoment : moment₁ Y ≤ B := by
    have hi : moment₁ Y ≤ ∑'l:ℕ,(1+(l:ℝ))*weight Y l := by
      apply hm.tsum_le_tsum _ hsource.1
      intro l
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
        (weight_nonneg Y hY l)
    exact (hi.trans hsource.2).trans hMA
  have hT0 : 0 ≤ Theta Y := tsum_nonneg (fun l => weight_nonneg Y hY l)
  have hM0 : 0 ≤ moment₁ Y := tsum_nonneg (fun l =>
    mul_nonneg (Nat.cast_nonneg _) (weight_nonneg Y hY l))
  exact ⟨⟨hA0,hAb'⟩,⟨hT0,hTheta⟩,⟨hM0,hMoment⟩⟩

theorem degreeCorrection_linear_markings : ∃ C : ℝ, 0 < C ∧
    ∀ d : List ℕ, ∀ Y ∈ Icc 0 y₀,
      |degreeCorrection d Y| ≤ C*((d.length:ℝ)+2)*((d.sum:ℝ)+1)^2 := by
  obtain ⟨B,hB,hKernel⟩ := degree_correction_kernel_uniform
  have hB0 : 0 < B := zero_lt_one.trans_le hB
  refine ⟨B*(5*B+2),by positivity,?_⟩
  intro d Y hY
  obtain ⟨hA,hTheta,hMoment⟩ := hKernel Y hY
  let q := (d.filter (fun k => 0<k)).length
  have hq : q ≤ d.length := List.length_filter_le (fun k => decide (0<k)) d
  have hqD : q ≤ d.sum := positive_degree_count_le_sum d
  have hqR : (q:ℝ) ≤ (d.length:ℝ) := by exact_mod_cast hq
  have hqDR : (q:ℝ) ≤ (d.sum:ℝ) := by exact_mod_cast hqD
  have he := degree_correction_linear_bound (A Y) (Theta Y) (moment₁ Y) (d.sum:ℝ) (d.length:ℝ)
    (q:ℝ) B hB hA hTheta hMoment (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    ⟨Nat.cast_nonneg _,hqR⟩ hqDR
  simpa only [degreeCorrection, q] using he

/-- The remainder through the first correction has the quadratic marking
loss and quartic degree loss of the sharp numerical profile estimate. -/
theorem profile_linear_markings_second_order (P : PsiTheory) :
    ∃ η C : ℝ, 0 < η ∧ η ≤ 1/4 ∧ 0 < C ∧ ∀ g p : ℕ,
      2 ≤ g → 1 ≤ p → (p:ℝ)+2 ≤ η*(complexity g p:ℝ) →
      ∀ d : List ℕ, d.length=p → ∀ Y ∈ Icc (0:ℝ) y₀,
        |profile P g d Y-(1-degreeCorrection d Y/(complexity g p:ℝ))| ≤
          C*((p:ℝ)+2)^2*((d.sum:ℝ)+1)^4/(complexity g p:ℝ)^2 := by
  obtain ⟨η,C,hη,hηq,hC,hStep⟩ := first_degree_adjacent_linear_markings P
  obtain ⟨D,hD,hCoeff⟩ := degreeCorrection_linear_markings
  refine ⟨η,C+D+1,hη,hηq,by positivity,?_⟩
  intro g p hg hp hWin d hd Y hY
  let h : ℝ := complexity g p
  let K : ℝ := (p:ℝ)+2
  have hK : 2 ≤ K := le_add_of_nonneg_left (Nat.cast_nonneg p)
  have hKp : 0 ≤ K := by linarith
  have hh : 0 < h := by
    unfold h
    exact_mod_cast (show 0 < complexity g p by unfold complexity; omega)
  by_cases hs : (d.sum:ℝ) ≤ h/2
  · have hs' := first_degree_small_telescope P p hp g (by omega) Y hY (C*K^2)
      (by positivity) (fun t e he hsmall => hStep g p hg hp hWin t e he hsmall Y hY) d hd hs
    exact hs'.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith : C ≤ C+D+1) (sq_nonneg K))
      (by positivity)) (sq_nonneg h))
  · have hStable : Stable g d.length := by rw [hd]; unfold Stable; omega
    have hProfile := normalized_profile_bounds P g d hStable (by omega) Y hY
    have hCoeff' := hCoeff d Y hY
    rw [hd] at hCoeff'
    have he := Analysis.large_degree_quartic_error (D*K) (degreeCorrection d Y)
      (profile P g d Y) (d.sum:ℝ) h (by positivity) (Nat.cast_nonneg _) hh hProfile hCoeff'
      (le_of_not_ge hs)
    apply he.trans
    have hKsq : K ≤ K^2 := by nlinarith only [mul_nonneg hKp (show 0 ≤ K-1 by linarith)]
    have hKs : 1 ≤ K^2 := by linarith
    have hCB : 1+D*K ≤ (C+D+1)*K^2 := by
      have he := mul_le_mul_of_nonneg_left hKsq hD.le
      have he' := mul_nonneg hC.le (sq_nonneg K)
      nlinarith only [he,he',hKs]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hCB (by positivity)) (sq_nonneg h)

end WP
