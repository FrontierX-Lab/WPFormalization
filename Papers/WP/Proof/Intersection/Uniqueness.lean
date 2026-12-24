import Papers.WP.Proof.Intersection.PrimitivePositivity

/-!
# Uniqueness of the numerical ψ-intersection theory

The dimension and unstable-zero conventions, the two initial values, and DVV
determine all values of `PsiTheory.psi`. The induction includes unstable factors
in the separating term: their product is zero, so no decrease of their
individual complexities is needed.

This is uniqueness of the numerical interface. It does not construct an
inhabitant, Deligne–Mumford spaces, or geometric intersection numbers.
-/

noncomputable section
namespace WP

private theorem weighted_unique_aux (P Q : PsiTheory) (h : ℕ) :
    ∀ g : ℕ, ∀ d : List ℤ, complexity g d.length = h →
      weighted P.psi g d = weighted Q.psi g d := by
  induction h using Nat.strong_induction_on with
  | h h ih =>
    intro g d he
    by_cases hst : Stable g d.length
    · by_cases hd : ∀ k ∈ d, 0 ≤ k
      · by_cases hdim : d.sum = 3 * (g : ℤ) - 3 + d.length
        · by_cases hsmall : h ≤ 1
          · have hc : (g = 0 ∧ d.length = 3) ∨ (g = 1 ∧ d.length = 1) := by
              unfold complexity at he
              unfold Stable at hst
              omega
            rcases hc with ⟨rfl, hn⟩ | ⟨rfl, hn⟩
            · have hs : d.sum = 0 := by rw [hn] at hdim; norm_num at hdim; exact hdim
              have ht := eq_replicate_zero_of_nonneg_sum d hd hs
              rw [hn] at ht
              rw [ht]
              simp [weighted, P.base₀, Q.base₀]
            · obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hn
              have ha : a = 1 := by simpa using hdim
              rw [ha]
              simp [weighted, P.base₁, Q.base₁]
          · have hlarge : 2 ≤ h := by omega
            cases d with
            | nil =>
              simp only [Stable, List.length_nil] at hst
              simp only [List.sum_nil, List.length_nil, Nat.cast_zero] at hdim
              omega
            | cons p d =>
              have hp : 0 ≤ p := hd p (by simp)
              have hdt : ∀ k ∈ d, 0 ≤ k := fun k hk => hd k (by simp [hk])
              change 2 * g + (d.length + 1) - 2 = h at he
              have hvP := P.dvv g p.toNat d hdt (by unfold complexity; omega)
              have hvQ := Q.dvv g p.toNat d hdt (by unfold complexity; omega)
              rw [Int.toNat_of_nonneg hp] at hvP hvQ
              rw [hvP, hvQ]
              unfold dvvRHS
              apply congrArg₂ (· + ·)
              · apply congrArg₂ (· + ·)
                · apply Finset.sum_congr rfl
                  intro j hj
                  have hj' := Finset.mem_range.mp hj
                  apply congrArg (fun x => (2 * (d[j]! : ℝ) + 1) * x)
                  let c : List ℤ := ((p.toNat : ℤ) + d[j]! - 1) :: d.eraseIdx j
                  have hc : complexity g c.length < h := by
                    dsimp only [c]
                    simp only [List.length_cons, List.length_eraseIdx_of_lt hj']
                    unfold complexity
                    omega
                  exact ih _ hc g c rfl
                · by_cases hg : g = 0
                  · simp [hg]
                  · simp only [hg, ite_false]
                    apply congrArg (fun x : ℝ => (1 / 2) * x)
                    apply Finset.sum_congr rfl
                    intro u hu
                    let c : List ℤ := (u : ℤ) :: ((p.toNat : ℤ) - 2 - u) :: d
                    have hc : complexity (g - 1) c.length < h := by
                      dsimp only [c]
                      simp only [List.length_cons]
                      unfold complexity
                      omega
                    exact ih _ hc (g - 1) c rfl
              · apply congrArg (fun x : ℝ => (1 / 2) * x)
                apply Finset.sum_congr rfl
                intro u hu
                apply Finset.sum_congr rfl
                intro g₁ hg₁
                apply Finset.sum_congr rfl
                intro I hI
                let c₁ : List ℤ := (u : ℤ) :: selected d I
                let c₂ : List ℤ := ((p.toNat : ℤ) - 2 - u) ::
                  selected d ((Finset.range d.length) \ I)
                by_cases hs₁ : Stable g₁ c₁.length
                · by_cases hs₂ : Stable (g - g₁) c₂.length
                  · have hg₁' : g₁ ≤ g := by have := Finset.mem_range.mp hg₁; omega
                    have hpart := selected_partition_length d I
                    have hc₁ : complexity g₁ c₁.length < h := by
                      dsimp only [c₁]
                      simp only [List.length_cons]
                      unfold complexity
                      dsimp only [c₁, c₂] at hs₁ hs₂
                      simp only [Stable, List.length_cons] at hs₁ hs₂
                      omega
                    have hc₂ : complexity (g - g₁) c₂.length < h := by
                      dsimp only [c₂]
                      simp only [List.length_cons]
                      unfold complexity
                      dsimp only [c₁, c₂] at hs₁ hs₂
                      simp only [Stable, List.length_cons] at hs₁ hs₂
                      omega
                    exact congrArg₂ (· * ·) (ih _ hc₁ g₁ c₁ rfl)
                      (ih _ hc₂ (g - g₁) c₂ rfl)
                  · have hzP := P.vanish (g - g₁) c₂ (Or.inl hs₂)
                    have hzQ := Q.vanish (g - g₁) c₂ (Or.inl hs₂)
                    change weighted P.psi g₁ c₁ * weighted P.psi (g - g₁) c₂ =
                      weighted Q.psi g₁ c₁ * weighted Q.psi (g - g₁) c₂
                    simp only [weighted, hzP, hzQ, mul_zero]
                · have hzP := P.vanish g₁ c₁ (Or.inl hs₁)
                  have hzQ := Q.vanish g₁ c₁ (Or.inl hs₁)
                  change weighted P.psi g₁ c₁ * weighted P.psi (g - g₁) c₂ =
                    weighted Q.psi g₁ c₁ * weighted Q.psi (g - g₁) c₂
                  simp only [weighted, hzP, hzQ, mul_zero, zero_mul]
        · have hzP := P.vanish g d (Or.inr (Or.inr hdim))
          have hzQ := Q.vanish g d (Or.inr (Or.inr hdim))
          simp [weighted, hzP, hzQ]
      · have hneg : ∃ k ∈ d, k < 0 := by push Not at hd; exact hd
        have hzP := P.vanish g d (Or.inr (Or.inl hneg))
        have hzQ := Q.vanish g d (Or.inr (Or.inl hneg))
        simp [weighted, hzP, hzQ]
    · have hzP := P.vanish g d (Or.inl hst)
      have hzQ := Q.vanish g d (Or.inl hst)
      simp [weighted, hzP, hzQ]

/-- Any two numerical ψ-theories have the same weighted intersection numbers. -/
theorem weighted_unique (P Q : PsiTheory) (g : ℕ) (d : List ℤ) :
    weighted P.psi g d = weighted Q.psi g d :=
  weighted_unique_aux P Q (complexity g d.length) g d rfl

/-- DVV and the fixed initial values determine every numerical ψ-intersection number.
No geometric existence assertion is made. -/
theorem psi_unique (P Q : PsiTheory) (g : ℕ) (d : List ℤ) :
    P.psi g d = Q.psi g d := by
  have h := weighted_unique P Q g d
  exact mul_left_cancel₀ (ne_of_gt (doubleWeight_pos d)) h

/-- Equality of the data fields also gives equality of the numerical interface records. -/
theorem PsiTheory.eq_of_unique (P Q : PsiTheory) : P = Q := by
  have h : P.psi = Q.psi := funext fun g => funext fun d => psi_unique P Q g d
  cases P
  cases Q
  cases h
  rfl

/-- A property of the numerical theory transfers without any change of normalization. -/
theorem PsiTheory.transfer (P Q : PsiTheory) (F : PsiTheory → Prop) (h : F Q) : F P := by
  rw [P.eq_of_unique Q]
  exact h

/-- Pure intersection numbers are independent of the choice of numerical theory. -/
theorem pure_unique (P Q : PsiTheory) (g : ℕ) (d : List ℕ) :
    pure P g d = pure Q g d := psi_unique P Q g (d.map Int.ofNat)

/-- The normalized numbers of Eq. 4.3 transfer with their original scaling. -/
theorem pureC_unique (P Q : PsiTheory) (g : ℕ) (d : List ℕ) :
    pureC P g d = pureC Q g d := by
  simp only [pureC, pure_unique P Q]

/-- The finite background transform transfers at every real parameter. -/
theorem shifted_unique (P Q : PsiTheory) (g : ℕ) (d : List ℕ) (Y : ℝ) :
    shifted P g d Y = shifted Q g d Y := by
  rw [P.eq_of_unique Q]

/-- Eq. 4.6 transfers both in the interior and at its distinguished endpoint. -/
theorem normalized_unique (P Q : PsiTheory) (g : ℕ) (d : List ℕ) (Y : ℝ) :
    normalized P g d Y = normalized Q g d Y := by
  rw [P.eq_of_unique Q]

/-- The numerical mixed bracket has the same normalization in both theories. -/
theorem mixedBracket_unique (P Q : PsiTheory) (g : ℕ) (d : List ℕ) :
    mixedBracket P g d = mixedBracket Q g d := by
  rw [P.eq_of_unique Q]

end WP
