import Papers.WP.Proof.External.Classical.ActualGeometricPsiFromTopPairing

/-! Only weakly increasing tuples of indices at least two require a geometric
pivot calculation. The other tuples reduce by forgetting a marking. -/

noncomputable section
set_option autoImplicit false

universe u
namespace WP.External.TopPairing

/-- One pivot per partition of the excess degree, with no genus zero or genus one terms. -/
def GeometricPartitionDVV (D : ∀ g n, DMClasses.{u} g n) : Prop :=
  ∀ (g pivot : ℕ) (d : List ℤ), 2 ≤ g → 2 ≤ pivot →
    ((pivot : ℤ) :: d).Pairwise (· ≤ ·) → d.length + 1 ≤ 3 * g - 3 →
    ((pivot : ℤ) :: d).sum = 3 * (g : ℤ) - 3 + ((pivot : ℤ) :: d).length →
    weighted (geometricPsi D) g ((pivot : ℤ) :: d) = dvvRHS (geometricPsi D) g pivot d

private theorem sorted_copy (d : List ℤ) :
    ∃ e, d.Perm e ∧ e.Pairwise (· ≤ ·) := by
  let le := fun a b : ℤ => decide (a ≤ b)
  have ht : ∀ a b c, le a b → le b c → le a c := by
    simp only [le, decide_eq_true_eq]
    exact fun _ _ _ => le_trans
  have hf : ∀ a b, le a b || le b a := by
    intro a b
    simp only [le, Bool.or_eq_true, decide_eq_true_eq]
    exact le_total _ _
  refine ⟨_, (List.mergeSort_perm d le).symm, ?_⟩
  simpa only [le, decide_eq_true_eq] using List.pairwise_mergeSort ht hf d

private theorem twice_length (d : List ℤ) (hd : ∀ k ∈ d, 2 ≤ k) :
    2 * (d.length : ℤ) ≤ d.sum := by
  induction d with
  | nil => simp
  | cons x xs ih =>
    have hx := hd x (by simp)
    have hr := ih (fun k hk => hd k (by simp [hk]))
    simp only [List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    omega

variable (D : ∀ g n, DMClasses.{u} g n) (Q : PsiTheory)

private theorem rhs (h g : ℕ) (p : ℤ) (d : List ℤ) (he : 2 * g + (d.length + 1) - 2 = h)
    (hlarge : 2 ≤ h) (ih : ∀ i, i < h → ∀ g (d : List ℤ), complexity g d.length = i →
      weighted (geometricPsi D) g d = weighted Q.psi g d) :
    dvvRHS (geometricPsi D) g p.toNat d = dvvRHS Q.psi g p.toNat d := by
  have hv := geometricPsi_vanish_of_pairing D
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
        intro u _hu
        let c : List ℤ := (u : ℤ) :: ((p.toNat : ℤ) - 2 - u) :: d
        have hc : complexity (g - 1) c.length < h := by
          dsimp only [c]
          simp only [List.length_cons]
          unfold complexity
          omega
        exact ih _ hc (g - 1) c rfl
  · apply congrArg (fun x : ℝ => (1 / 2) * x)
    apply Finset.sum_congr rfl
    intro u _hu
    apply Finset.sum_congr rfl
    intro g₁ hg₁
    apply Finset.sum_congr rfl
    intro I _hI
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
      · have hzP := hv (g - g₁) c₂ (Or.inl hs₂)
        have hzQ := Q.vanish (g - g₁) c₂ (Or.inl hs₂)
        change weighted (geometricPsi D) g₁ c₁ *
          weighted (geometricPsi D) (g - g₁) c₂ =
          weighted Q.psi g₁ c₁ * weighted Q.psi (g - g₁) c₂
        simp only [weighted, hzP, hzQ, mul_zero]
    · have hzP := hv g₁ c₁ (Or.inl hs₁)
      have hzQ := Q.vanish g₁ c₁ (Or.inl hs₁)
      change weighted (geometricPsi D) g₁ c₁ *
        weighted (geometricPsi D) (g - g₁) c₂ =
        weighted Q.psi g₁ c₁ * weighted Q.psi (g - g₁) c₂
      simp only [weighted, hzP, hzQ, mul_zero, zero_mul]

variable (h₀ : geometricPsi D 0 [0, 0, 0] = 1) (h₁ : geometricPsi D 1 [1] = 1 / 24)
    (hsym : ∀ (g : ℕ) (d e : List ℤ), d.Perm e → geometricPsi D g d = geometricPsi D g e)
    (hstr : ∀ (g : ℕ) (d : List ℤ), Stable g d.length →
      geometricPsi D g (0 :: d) =
        ∑ j ∈ Finset.range d.length, geometricPsi D g (d.set j (d[j]! - 1)))
    (hdil : ∀ (g : ℕ) (d : List ℤ), Stable g d.length →
      geometricPsi D g (1 :: d) = (2 * (g : ℝ) - 2 + d.length) * geometricPsi D g d)
    (hmain : GeometricPartitionDVV D)

include h₀ h₁ hsym hstr hdil hmain in
private theorem comparison (h : ℕ) :
    ∀ g (d : List ℤ), complexity g d.length = h → geometricPsi D g d = Q.psi g d := by
  induction h using Nat.strong_induction_on with
  | h h ih =>
    intro g L hc
    obtain ⟨d, hL, hs⟩ := sorted_copy L
    rw [hsym g L d hL, Q.symmetry g L d hL]
    rw [hL.length_eq] at hc
    by_cases hv : ¬ Stable g d.length ∨ (∃ k ∈ d, k < 0) ∨
        d.sum ≠ 3 * (g : ℤ) - 3 + d.length
    · rw [geometricPsi_vanish_of_pairing D g d hv, Q.vanish g d hv]
    push Not at hv
    obtain ⟨hst, hd, hdim⟩ := hv
    by_cases hsmall : h ≤ 1
    · have hl : (g = 0 ∧ d.length = 3) ∨ (g = 1 ∧ d.length = 1) := by
        unfold complexity at hc
        unfold Stable at hst
        omega
      rcases hl with ⟨rfl, hn⟩ | ⟨rfl, hn⟩
      · have hz : d.sum = 0 := by rw [hn] at hdim; norm_num at hdim; exact hdim
        have ht := eq_replicate_zero_of_nonneg_sum d hd hz
        rw [hn] at ht
        rw [ht]
        exact h₀.trans Q.base₀.symm
      · obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hn
        have ha : a = 1 := by simpa using hdim
        rw [ha, h₁, Q.base₁]
    cases d with
    | nil =>
      simp only [Stable, List.length_nil] at hst
      simp only [List.sum_nil, List.length_nil, Nat.cast_zero] at hdim
      omega
    | cons p d =>
      have hp := hd p (by simp)
      change 2 * g + (d.length + 1) - 2 = h at hc
      have hb : Stable g d.length := by unfold Stable; omega
      have hr : complexity g d.length < h := by unfold complexity; omega
      by_cases hzero : p = 0
      · rw [hzero, hstr g d hb, Q.string g d hb]
        apply Finset.sum_congr rfl
        intro j _
        exact ih _ (by simpa only [List.length_set] using hr :
          complexity g (d.set j (d[j]! - 1)).length < h) g _ rfl
      by_cases hone : p = 1
      · rw [hone, hdil g d hb, Q.dilaton g d hb, ih _ hr g d rfl]
      have htwo : 2 ≤ p := by omega
      have hbnd := twice_length (p :: d) (by
        intro k hk
        rcases List.mem_cons.mp hk with rfl | hk
        · exact htwo
        · exact htwo.trans ((List.pairwise_cons.mp hs).1 k hk))
      have hgenus : 2 ≤ g ∧ d.length + 1 ≤ 3 * g - 3 := by
        simp only [List.length_cons] at hbnd hdim
        omega
      have hP := hmain g p.toNat d hgenus.1 (by omega)
        (by rw [Int.toNat_of_nonneg hp]; exact hs) hgenus.2
        (by rw [Int.toNat_of_nonneg hp]; exact hdim)
      have hQ := Q.dvv g p.toNat d (fun k hk => hd k (by simp [hk]))
        (by unfold complexity; omega)
      rw [Int.toNat_of_nonneg hp] at hP hQ
      apply mul_left_cancel₀ (ne_of_gt (doubleWeight_pos (p :: d)))
      change weighted (geometricPsi D) g (p :: d) = weighted Q.psi g (p :: d)
      rw [hP, hQ]
      apply rhs D Q h g p d hc (by omega)
      intro i hi j a he
      exact congrArg (doubleWeight a * ·) (ih i hi j a he)

include h₀ h₁ hsym hstr hdil hmain in
/-- The full signed pairing follows by induction using the least pivot only. -/
theorem geometricPsi_eq_of_partitionDVV : geometricPsi D = Q.psi := by
  funext g d
  exact comparison D Q h₀ h₁ hsym hstr hdil hmain _ g d rfl

include Q h₀ h₁ hsym hstr hdil hmain in
/-- The sorted equations recover every top-degree pivot, including all
reorderings, zero pivots, unit pivots and both low genera. -/
theorem geometricTopDVV_of_partitionDVV : GeometricTopDVV D := by
  intro g pivot d hd hc _
  rw [geometricPsi_eq_of_partitionDVV D Q h₀ h₁ hsym hstr hdil hmain]
  exact Q.dvv g pivot d hd hc

end WP.External.TopPairing
