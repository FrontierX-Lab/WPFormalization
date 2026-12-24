import Papers.WP.Proof.External.Classical.ActualForgetfulSectionPairings

/-!
# Signed string and dilaton equations from the forgetful sections

Both equations are stated on all signed exponents. A lowering at a zero
degree gives a vanishing summand. An already negative exponent remains
negative in every lowered list. No numerical theory is needed.
-/

noncomputable section
set_option autoImplicit false

universe u
namespace WP.External.TopPairing

/-- Pullback, section intersections, and degree of the new cotangent class
on the fibers of the forgetful morphism. -/
def ForgetfulSectionData (D : ∀ g n, DMClasses.{u} g n) : Prop :=
  ∀ g n, Stable g n →
    let B := D g n
    let C := D g (n + 1)
    ∃ (f : B.Carrier →+* C.Carrier) (E : Fin n → C.Carrier),
      (∀ i : Fin n, C.psi i.succ = f (B.psi i) + E i) ∧
      (∀ i : Fin n, E i * C.psi i.succ = 0) ∧
      (∀ i j, i ≠ j → E i * E j = 0) ∧
      (∀ i, C.psi 0 * E i = 0) ∧
      (∀ a, C.integral (f a) = 0) ∧
      (∀ i a, C.integral (E i * f a) = B.integral a) ∧
      ∀ a, C.integral (C.psi 0 * f a) = (2 * (g : ℝ) - 2 + n) * B.integral a

private theorem integral_ofFn (D : ∀ g n, DMClasses.{u} g n) (g n : ℕ) (a : Fin n → ℕ) :
    pureIntegral D g (List.ofFn a) = (D g n).integral (∏ i, (D g n).psi i ^ a i) := by
  suffices ∀ d : List ℕ, List.ofFn a = d →
      pureIntegral D g d = (D g n).integral (∏ i, (D g n).psi i ^ a i) from this _ rfl
  intro d hd
  have hn : n = d.length := by
    simpa only [List.length_ofFn] using congrArg List.length hd
  subst n
  have he : a = fun i : Fin d.length => d[i] := by
    apply List.ofFn_injective
    rw [hd]
    symm
    exact List.ofFn_getElem
  subst a
  rfl

/-- Compute a nonnegative signed tuple without changing its length. -/
theorem geometricPsi_of_nonneg (D : ∀ g n, DMClasses.{u} g n) (g : ℕ) (d : List ℤ)
    (hs : Stable g d.length) (hd : ∀ k ∈ d, 0 ≤ k) :
    geometricPsi D g d =
      (D g d.length).integral (∏ i : Fin d.length, (D g d.length).psi i ^ d[i].toNat) := by
  have he : List.ofFn (fun i : Fin d.length => d[i].toNat) = d.map Int.toNat := by
    calc
      _ = (List.ofFn (fun i : Fin d.length => d[i])).map Int.toNat := by
        rw [List.map_ofFn]
        rfl
      _ = _ := congrArg (List.map Int.toNat) List.ofFn_getElem
  rw [geometricPsi, ite_eq_left ⟨hs, hd⟩, ← he, integral_ofFn]

private theorem psi_insert (D : ∀ g n, DMClasses.{u} g n) (g p : ℕ) (d : List ℤ)
    (hs : Stable g d.length) (hd : ∀ k ∈ d, 0 ≤ k) :
    geometricPsi D g ((p : ℤ) :: d) =
      (D g (d.length + 1)).integral ((D g (d.length + 1)).psi 0 ^ p *
        ∏ i : Fin d.length, (D g (d.length + 1)).psi i.succ ^ d[i].toNat) := by
  have hs' : Stable g ((p : ℤ) :: d).length := by
    unfold Stable at hs ⊢
    rw [List.length_cons]
    omega
  have hd' : ∀ k ∈ ((p : ℤ) :: d), 0 ≤ k := by
    intro k hk
    rcases List.mem_cons.mp hk with rfl | hk
    · exact Int.natCast_nonneg p
    · exact hd k hk
  rw [geometricPsi_of_nonneg D g _ hs' hd']
  erw [Fin.prod_univ_succ]
  rfl

private theorem lowering_map (d : List ℤ) (i : Fin d.length) :
    (d.set i.val (d[i] - 1)).map Int.toNat =
      List.ofFn (Function.update (fun j : Fin d.length => d[j].toNat) i (d[i].toNat - 1)) := by
  apply List.ext_getElem
  · simp
  intro j hj hk
  have hj' : j < d.length := by simpa using hj
  rw [List.getElem_map, List.getElem_set, List.getElem_ofFn]
  by_cases he : i.val = j
  · subst j
    simp only [ite_true, Function.update_self]
    omega
  · have hne : (⟨j, hj'⟩ : Fin d.length) ≠ i := fun e => he (congrArg Fin.val e.symm)
    rw [Function.update_of_ne hne]
    simp [he]

private theorem psi_lower (D : ∀ g n, DMClasses.{u} g n) (g : ℕ) (d : List ℤ)
    (hs : Stable g d.length) (hd : ∀ k ∈ d, 0 ≤ k) (i : Fin d.length) :
    geometricPsi D g (d.set i.val (d[i] - 1)) =
      if d[i].toNat = 0 then 0 else
        (D g d.length).integral ((D g d.length).psi i ^ (d[i].toNat - 1) *
          ∏ j ∈ Finset.univ.erase i, (D g d.length).psi j ^ d[j].toNat) := by
  have hperm := List.set_perm_cons_eraseIdx (l := d) i.isLt (d[i] - 1)
  by_cases hi : d[i].toNat = 0
  · rw [ite_eq_left hi]
    apply geometricPsi_vanish_of_pairing
    exact Or.inr (Or.inl ⟨d[i] - 1, hperm.mem_iff.mpr (by simp), by omega⟩)
  · rw [ite_eq_right hi]
    have hs' : Stable g (d.set i.val (d[i] - 1)).length := by simpa using hs
    have hd' : ∀ k ∈ d.set i.val (d[i] - 1), 0 ≤ k := by
      intro k hk
      rcases List.mem_cons.mp (hperm.mem_iff.mp hk) with rfl | hk
      · omega
      · exact hd _ (List.mem_of_mem_eraseIdx hk)
    rw [geometricPsi, ite_eq_left ⟨hs', hd'⟩, lowering_map, integral_ofFn]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
    congr 2
    apply Finset.prod_congr rfl
    intro j hj
    rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]

private theorem psi_lower_negative (D : ∀ g n, DMClasses.{u} g n) (g : ℕ) (d : List ℤ)
    (hneg : ∃ k ∈ d, k < 0) (i : Fin d.length) :
    geometricPsi D g (d.set i.val (d[i] - 1)) = 0 := by
  obtain ⟨k, hk, hlt⟩ := hneg
  have hperm := List.set_perm_cons_eraseIdx (l := d) i.isLt (d[i] - 1)
  apply geometricPsi_vanish_of_pairing
  right
  left
  rcases List.mem_cons.mp ((List.getElem_cons_eraseIdx_perm i.isLt).mem_iff.mpr hk) with rfl | hk
  · change d[i] < 0 at hlt
    exact ⟨d[i] - 1, hperm.mem_iff.mpr (by simp), by omega⟩
  · exact ⟨k, hperm.mem_iff.mpr (List.mem_cons_of_mem _ hk), hlt⟩

/-- The original signed string law on every stable tuple. -/
theorem geometricPsi_string (D : ∀ g n, DMClasses.{u} g n) (h : ForgetfulSectionData D)
    (g : ℕ) (d : List ℤ) (hs : Stable g d.length) :
    geometricPsi D g (0 :: d) =
      ∑ j ∈ Finset.range d.length, geometricPsi D g (d.set j (d[j]! - 1)) := by
  rw [← Fin.sum_univ_eq_sum_range]
  by_cases hd : ∀ k ∈ d, 0 ≤ k
  · obtain ⟨f, E, hold, hself, hdis, _, hz, hsec, _⟩ := h g d.length hs
    have he := forgetful_string_pairing _ _ f E hold hself hdis
      (fun i : Fin d.length => d[i].toNat) hz hsec
    have hi := psi_insert D g 0 d hs hd
    rw [Nat.cast_zero, pow_zero, one_mul, he] at hi
    rw [hi]
    apply Finset.sum_congr rfl
    intro i _
    rw [show d[i.val]! = d[i] by simp [i.isLt]]
    exact (psi_lower D g d hs hd i).symm
  · push Not at hd
    have hneg : ∃ k ∈ (0 :: d), k < 0 := by
      obtain ⟨k, hk, hlt⟩ := hd
      exact ⟨k, List.mem_cons_of_mem _ hk, hlt⟩
    rw [geometricPsi_vanish_of_pairing D _ _ (Or.inr (Or.inl hneg))]
    symm
    apply Finset.sum_eq_zero
    intro i _
    rw [show d[i.val]! = d[i] by simp [i.isLt]]
    exact psi_lower_negative D g d hd i

/-- The original signed dilaton law on every stable tuple. -/
theorem geometricPsi_dilaton (D : ∀ g n, DMClasses.{u} g n) (h : ForgetfulSectionData D)
    (g : ℕ) (d : List ℤ) (hs : Stable g d.length) :
    geometricPsi D g (1 :: d) = (2 * (g : ℝ) - 2 + d.length) * geometricPsi D g d := by
  by_cases hd : ∀ k ∈ d, 0 ≤ k
  · obtain ⟨f, E, hold, hself, hdis, hnew, _, _, hdeg⟩ := h g d.length hs
    have he := forgetful_dilaton_pairing _ _ f E hold hself hdis
      (fun i : Fin d.length => d[i].toNat) hnew hdeg
    have hi := psi_insert D g 1 d hs hd
    rw [Nat.cast_one, pow_one, he, ← geometricPsi_of_nonneg D g d hs hd] at hi
    exact hi
  · push Not at hd
    have hneg : ∃ k ∈ (1 :: d), k < 0 := by
      obtain ⟨k, hk, hlt⟩ := hd
      exact ⟨k, List.mem_cons_of_mem _ hk, hlt⟩
    rw [geometricPsi_vanish_of_pairing D _ _ (Or.inr (Or.inl hneg)),
      geometricPsi_vanish_of_pairing D _ _ (Or.inr (Or.inl hd)), mul_zero]

end WP.External.TopPairing
