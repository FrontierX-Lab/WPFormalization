import Papers.WP.Proof.External.Classical.ActualGeometricPsiFromTopPairing

/-!
# Forgetful section corrections in the same intersection algebra

The hypotheses describe the pullback of old cotangent classes, disjointness
of the sections, and intersection on each section. The string and dilaton
integrals are derived by a finite ring calculation. The kappa projection
uses the same sections and the projection formula for the pushforward.
-/

noncomputable section
set_option autoImplicit false

universe u
namespace WP.External.TopPairing

private theorem corrected_power {A : Type*} [CommRing A] (a b e : A)
    (h : a = b + e) (he : e * a = 0) (d : ℕ) :
    a ^ d = b ^ d + e * (if d = 0 then 0 else b ^ (d - 1)) := by
  have haa : a * a = b * a := by
    calc
      _ = (b + e) * a := congrArg (· * a) h
      _ = _ := by rw [add_mul, he, add_zero]
  have hp (j : ℕ) : a ^ (j + 1) = b ^ j * a := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ _ (j + 1), ih, mul_assoc, haa, pow_succ, mul_assoc]
  cases d with
  | zero => simp
  | succ d =>
    rw [hp, h]
    simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel, pow_succ]
    ring

private theorem disjoint_product {A : Type*} [CommRing A] {n : ℕ}
    (a b e r : Fin n → A) (h : ∀ i, a i = b i + e i * r i)
    (hd : ∀ i j, i ≠ j → e i * e j = 0) (s : Finset (Fin n)) :
    (∏ i ∈ s, a i) = (∏ i ∈ s, b i) +
      ∑ i ∈ s, e i * r i * ∏ j ∈ s.erase i, b j := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, ih, Finset.sum_insert hi,
      Finset.erase_insert hi, mul_add, h i, add_mul, Finset.mul_sum]
    have hsum :
        (∑ j ∈ s, (b i + e i * r i) * (e j * r j * ∏ k ∈ s.erase j, b k)) =
          ∑ j ∈ s, e j * r j * ∏ k ∈ (insert i s).erase j, b k := by
      apply Finset.sum_congr rfl
      intro j hj
      have hij : i ≠ j := by rintro rfl; exact hi hj
      have hi' : i ∉ s.erase j := fun h' => hi (Finset.mem_of_mem_erase h')
      rw [Finset.erase_insert_of_ne hij, Finset.prod_insert hi']
      linear_combination r i * r j * (∏ k ∈ s.erase j, b k) * hd i j hij
    rw [hsum, add_assoc]

section Forget

variable {g n : ℕ} (B : DMClasses.{u} g n) (C : DMClasses.{u} g (n + 1))
    (f : B.Carrier →+* C.Carrier) (E : Fin n → C.Carrier)
    (hold : ∀ i : Fin n, C.psi i.succ = f (B.psi i) + E i)
    (hself : ∀ i : Fin n, E i * C.psi i.succ = 0)
    (hdis : ∀ i j, i ≠ j → E i * E j = 0)

include hold hself hdis in
private theorem old_product (d : Fin n → ℕ) :
    (∏ i : Fin n, C.psi i.succ ^ d i) = f (∏ i, B.psi i ^ d i) +
      ∑ i, E i * f ((if d i = 0 then 0 else B.psi i ^ (d i - 1)) *
        ∏ j ∈ Finset.univ.erase i, B.psi j ^ d j) := by
  let r := fun i => if d i = 0 then 0 else f (B.psi i) ^ (d i - 1)
  have h := disjoint_product (fun i : Fin n => C.psi i.succ ^ d i)
    (fun i => f (B.psi i) ^ d i) E r
    (fun i => corrected_power _ _ _ (hold i) (hself i) (d i)) hdis Finset.univ
  simp only [r] at h
  simp only [map_prod f, map_pow f, map_mul f, apply_ite f, map_zero f, ← mul_assoc]
  exact h

include hold hself hdis in
/-- The section expansion removes one exponent. The term for a zero exponent vanishes. -/
theorem forgetful_string_pairing (d : Fin n → ℕ)
    (hzero : ∀ a, C.integral (f a) = 0)
    (hsection : ∀ i a, C.integral (E i * f a) = B.integral a) :
    C.integral (∏ i : Fin n, C.psi i.succ ^ d i) =
      ∑ i, if d i = 0 then 0 else B.integral
        (B.psi i ^ (d i - 1) * ∏ j ∈ Finset.univ.erase i, B.psi j ^ d j) := by
  rw [old_product B C f E hold hself hdis, map_add, hzero, zero_add, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [hsection]
  split
  · rw [zero_mul, map_zero]
  · rfl

include hold hself hdis in
/-- The new cotangent class kills each section term in the expansion. -/
theorem forgetful_dilaton_pairing (d : Fin n → ℕ)
    (hnew : ∀ i, C.psi 0 * E i = 0)
    (hdegree : ∀ a, C.integral (C.psi 0 * f a) =
      (2 * (g : ℝ) - 2 + n) * B.integral a) :
    C.integral (C.psi 0 * ∏ i : Fin n, C.psi i.succ ^ d i) =
      (2 * (g : ℝ) - 2 + n) * B.integral (∏ i, B.psi i ^ d i) := by
  rw [old_product B C f E hold hself hdis, mul_add, Finset.mul_sum]
  simp only [← mul_assoc, hnew, zero_mul, Finset.sum_const_zero, add_zero, hdegree]

end Forget

/-- On a base-changed family the residual section contributes exactly the new psi class. -/
theorem logarithmic_square_increment {A B : Type*} [CommRing A] [CommRing B]
    (p : A →+ B) (x s : A) (hs : s ^ 2 = -(x * s)) :
    p ((x + s) ^ 2) = p (x ^ 2) + p (x * s) := by
  have h : (x + s) ^ 2 = x ^ 2 + x * s := by linear_combination hs
  rw [h, map_add]

/-- The pullback criterion for kappa projection can be checked using only
the projection formula, the new cotangent pushforward and the section corrections. -/
theorem kappaProjection_of_sections (D : ∀ g n, DMClasses.{u} g n)
    (data : ∀ g n, Stable g n →
      let B := D g n
      let C := D g (n + 1)
      ∃ (f : B.Carrier →+* C.Carrier) (p : C.Carrier →+ B.Carrier)
        (E : Fin n → C.Carrier),
        (∀ a, C.integral a = B.integral (p a)) ∧
        (∀ x a, p (x * f a) = p x * a) ∧
        p (C.psi 0 ^ 2) = B.kappa₁ ∧
        C.kappa₁ = f B.kappa₁ + C.psi 0 ∧
        (∀ i : Fin n, C.psi i.succ = f (B.psi i) + E i) ∧
        (∀ i, C.psi 0 * E i = 0)) :
    KappaProjection D := by
  apply kappaProjection_of_pullback D
  intro g n hs
  obtain ⟨f, p, E, hI, hp, hk, hlog, hold, hnew⟩ := data g n hs
  refine ⟨f, ?_, ?_, ?_⟩
  · intro a
    rw [hI, hp, hk]
  · rw [hlog, add_sub_cancel_right]
  · intro i
    rw [hold, mul_add, pow_two, mul_assoc _ _ (E i), hnew, mul_zero, add_zero]

end WP.External.TopPairing
