import Papers.WP.Proof.Intersection.PrimitivePositivity

/-! A finite rational evaluator for the exact numerical DVV interface.
The fuel is only an implementation parameter. Its correctness theorem below
identifies every output with the existing theory once the stable complexity is
covered; no existence of the theory or KdV identity is assumed. -/

namespace WP

def dvvRationalRHS (w : ℕ → List ℤ → ℚ) (g pivot : ℕ) (d : List ℤ) : ℚ :=
  (∑ j ∈ Finset.range d.length,
    (2 * (d[j]! : ℚ) + 1) * w g (((pivot : ℤ) + d[j]! - 1) :: d.eraseIdx j)) +
  (if g = 0 then 0 else (1 / 2 : ℚ) * ∑ u ∈ Finset.range (pivot - 1),
    w (g - 1) ((u : ℤ) :: ((pivot : ℤ) - 2 - u) :: d)) +
  (1 / 2 : ℚ) * ∑ u ∈ Finset.range (pivot - 1),
    ∑ j ∈ Finset.range (g + 1), ∑ I ∈ (Finset.range d.length).powerset,
      w j ((u : ℤ) :: selected d I) *
        w (g - j) (((pivot : ℤ) - 2 - u) :: selected d ((Finset.range d.length) \ I))

def dvvWeightedEval : ℕ → ℕ → List ℤ → ℚ
  | 0, _, _ => 0
  | h + 1, g, d =>
    if Stable g d.length ∧ (∀ k ∈ d, 0 ≤ k) ∧ d.sum = 3 * (g : ℤ) - 3 + d.length then
      if g = 0 ∧ d.length = 3 then 1
      else if g = 1 ∧ d.length = 1 then 1 / 8
      else match d with
        | [] => 0
        | p :: t => dvvRationalRHS (dvvWeightedEval h) g p.toNat t
    else 0

theorem dvvWeightedEval_unstable (h g : ℕ) (d : List ℤ) (hs : ¬ Stable g d.length) :
    dvvWeightedEval h g d = 0 := by
  cases h <;> simp [dvvWeightedEval, hs]

noncomputable section

/-- Every recursive call is justified by complexity when both splitting factors
are stable; otherwise the product is zero independently of the available fuel. -/
theorem dvvWeightedEval_correct (P : PsiTheory) (h g : ℕ) (d : List ℤ)
    (hfuel : complexity g d.length ≤ h) :
    (dvvWeightedEval h g d : ℝ) = weighted P.psi g d := by
  induction h generalizing g d with
  | zero =>
    have hs : ¬ Stable g d.length := by unfold complexity Stable at *; omega
    simp [dvvWeightedEval, weighted, P.vanish g d (Or.inl hs)]
  | succ h ih =>
    by_cases hst : Stable g d.length
    · by_cases hd : ∀ k ∈ d, 0 ≤ k
      · by_cases hdim : d.sum = 3 * (g : ℤ) - 3 + d.length
        · rw [dvvWeightedEval.eq_def]
          dsimp only
          rw [ite_eq_left ⟨hst, hd, hdim⟩]
          by_cases hb0 : g = 0 ∧ d.length = 3
          · rw [ite_eq_left hb0]
            rcases hb0 with ⟨rfl, hn⟩
            have ht := eq_replicate_zero_of_nonneg_sum d hd (by omega)
            rw [hn] at ht
            rw [ht]
            norm_num [weighted, doubleWeight, oddFactorial, Finset.prod_range_succ, P.base₀]
          · rw [ite_eq_right hb0]
            by_cases hb1 : g = 1 ∧ d.length = 1
            · rw [ite_eq_left hb1]
              rcases hb1 with ⟨rfl, hn⟩
              obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hn
              have ha : a = 1 := by simpa using hdim
              rw [ha]
              norm_num [weighted, doubleWeight, oddFactorial, Finset.prod_range_succ, P.base₁]
            · rw [ite_eq_right hb1]
              have hc : 2 ≤ complexity g d.length := by
                unfold complexity Stable at *
                omega
              cases d with
              | nil =>
                simp only [List.sum_nil, List.length_nil, Nat.cast_zero] at hdim
                simp only [Stable, List.length_nil] at hst
                omega
              | cons p d =>
                have hp : 0 ≤ p := hd p (by simp)
                have hdt : ∀ k ∈ d, 0 ≤ k := fun k hk => hd k (by simp [hk])
                have hv := P.dvv g p.toNat d hdt (by simpa using hc)
                rw [Int.toNat_of_nonneg hp] at hv
                rw [hv]
                change (dvvRationalRHS (dvvWeightedEval h) g p.toNat d : ℝ) = _
                simp only [dvvRationalRHS, dvvRHS]
                push_cast
                apply congrArg₂ (· + ·)
                · apply congrArg₂ (· + ·)
                  · apply Finset.sum_congr rfl
                    intro j hj
                    have hj' := Finset.mem_range.mp hj
                    apply congrArg (fun x : ℝ => (2 * (d[j]! : ℝ) + 1) * x)
                    apply ih
                    simp only [List.length_cons, List.length_eraseIdx_of_lt hj']
                    simp only [complexity, List.length_cons] at hfuel ⊢
                    omega
                  · by_cases hg : g = 0
                    · simp [hg]
                    · simp only [hg, ite_false]
                      push_cast
                      apply congrArg (fun x : ℝ => (1 / 2) * x)
                      apply Finset.sum_congr rfl
                      intro u hu
                      apply ih
                      simp only [complexity, List.length_cons] at hfuel ⊢
                      omega
                · apply congrArg (fun x : ℝ => (1 / 2) * x)
                  apply Finset.sum_congr rfl
                  intro u hu
                  apply Finset.sum_congr rfl
                  intro j hj
                  apply Finset.sum_congr rfl
                  intro I hI
                  let c₁ : List ℤ := (u : ℤ) :: selected d I
                  let c₂ : List ℤ := ((p.toNat : ℤ) - 2 - u) ::
                    selected d ((Finset.range d.length) \ I)
                  change (dvvWeightedEval h j c₁ : ℝ) * (dvvWeightedEval h (g - j) c₂ : ℝ) =
                    weighted P.psi j c₁ * weighted P.psi (g - j) c₂
                  by_cases hs₁ : Stable j c₁.length
                  · by_cases hs₂ : Stable (g - j) c₂.length
                    · have hjg : j ≤ g := by have := Finset.mem_range.mp hj; omega
                      have hpart := selected_partition_length d I
                      have hc₁ : complexity j c₁.length ≤ h := by
                        dsimp only [c₁]
                        simp only [List.length_cons]
                        dsimp only [c₁, c₂] at hs₁ hs₂
                        simp only [Stable, List.length_cons] at hs₁ hs₂
                        simp only [complexity, List.length_cons] at hfuel ⊢
                        omega
                      have hc₂ : complexity (g - j) c₂.length ≤ h := by
                        dsimp only [c₂]
                        simp only [List.length_cons]
                        dsimp only [c₁, c₂] at hs₁ hs₂
                        simp only [Stable, List.length_cons] at hs₁ hs₂
                        simp only [complexity, List.length_cons] at hfuel ⊢
                        omega
                      rw [ih _ _ hc₁, ih _ _ hc₂]
                    · rw [dvvWeightedEval_unstable h (g - j) c₂ hs₂]
                      simp [weighted, P.vanish (g - j) c₂ (Or.inl hs₂)]
                  · rw [dvvWeightedEval_unstable h j c₁ hs₁]
                    simp [weighted, P.vanish j c₁ (Or.inl hs₁)]
        · have hz := P.vanish g d (Or.inr (Or.inr hdim))
          simp [dvvWeightedEval, hdim, weighted, hz]
      · have hneg : ∃ k ∈ d, k < 0 := by push Not at hd; exact hd
        have hz := P.vanish g d (Or.inr (Or.inl hneg))
        simp [dvvWeightedEval, hd, weighted, hz]
    · simp [dvvWeightedEval, hst, weighted, P.vanish g d (Or.inl hst)]

/-- An exact rational value of every signed descendant list. -/
def psiRationalEval (g : ℕ) (d : List ℤ) : ℚ :=
  dvvWeightedEval (complexity g d.length) g d /
    (d.map (fun k => (oddFactorial k.toNat : ℚ))).prod

theorem psiRationalEval_correct (P : PsiTheory) (g : ℕ) (d : List ℤ) :
    (psiRationalEval g d : ℝ) = P.psi g d := by
  unfold psiRationalEval
  push_cast
  rw [dvvWeightedEval_correct P _ _ _ le_rfl]
  simp only [List.map_map]
  change weighted P.psi g d / doubleWeight d = _
  exact mul_div_cancel_left₀ _ (ne_of_gt (doubleWeight_pos d))


end
end WP
