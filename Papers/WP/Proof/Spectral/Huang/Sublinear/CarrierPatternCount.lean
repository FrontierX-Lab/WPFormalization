import Papers.WP.Proof.Spectral.Huang.RawUpper.HuangCarrierTails

/-! The count for the actual unordered carrier patterns used in Appendix S. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Spectral

open Finset

private def containingMinimum {k : ℕ} (family : Finset (Finset (Fin k))) (i : Fin k) :
    Option (Fin k) :=
  if h : ∃ A ∈ family, i ∈ A then
    some (h.choose.min' ⟨i, h.choose_spec.2⟩)
  else none

private theorem containingMinimum_of_mem {k : ℕ} (family : Finset (Finset (Fin k)))
    (hd : ∀ A ∈ family, ∀ B ∈ family, A ≠ B → Disjoint A B)
    (A : Finset (Fin k)) (hA : A ∈ family) (i : Fin k) (hi : i ∈ A) :
    containingMinimum family i = some (A.min' ⟨i, hi⟩) := by
  classical
  let h : ∃ B ∈ family, i ∈ B := ⟨A, hA, hi⟩
  rw [containingMinimum, dite_eq_left h]
  have hEq : h.choose = A := by
    by_contra hne
    exact (Finset.disjoint_left.mp (hd _ h.choose_spec.1 _ hA hne)) h.choose_spec.2 hi
  simp only [hEq]

private theorem containingMinimum_label_iff {k : ℕ} (family : Finset (Finset (Fin k)))
    (hd : ∀ A ∈ family, ∀ B ∈ family, A ≠ B → Disjoint A B)
    (A : Finset (Fin k)) (hA : A ∈ family) (hAn : A.Nonempty) (i : Fin k) :
    containingMinimum family i = some (A.min' hAn) ↔ i ∈ A := by
  classical
  refine ⟨?_, fun hi => containingMinimum_of_mem family hd A hA i hi⟩
  intro hi
  unfold containingMinimum at hi
  split_ifs at hi with h
  · have hmin := Option.some.inj hi
    have hEq : h.choose = A := by
      by_contra hne
      exact (Finset.disjoint_left.mp (hd _ h.choose_spec.1 _ hA hne))
        (h.choose.min'_mem _) (hmin.symm ▸ A.min'_mem hAn)
    exact hEq ▸ h.choose_spec.2

private theorem containingMinimum_injective {k : ℕ} {A B : Finset (Finset (Fin k))}
    (hAn : ∀ a ∈ A, a.Nonempty) (hBn : ∀ b ∈ B, b.Nonempty)
    (hAd : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → Disjoint a b)
    (hBd : ∀ a ∈ B, ∀ b ∈ B, a ≠ b → Disjoint a b)
    (h : containingMinimum A = containingMinimum B) : A = B := by
  classical
  have hsub {C D : Finset (Finset (Fin k))}
      (hCn : ∀ a ∈ C, a.Nonempty)
      (hCd : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → Disjoint a b)
      (hDd : ∀ a ∈ D, ∀ b ∈ D, a ≠ b → Disjoint a b)
      (hc : containingMinimum C = containingMinimum D) : C ⊆ D := by
    intro a ha
    obtain ⟨i, hi⟩ := hCn a ha
    have hci := containingMinimum_of_mem C hCd a ha i hi
    rw [hc] at hci
    have hd : ∃ b ∈ D, i ∈ b := by
      by_contra hn
      simp [containingMinimum, hn] at hci
    let b := hd.choose
    have hb := hd.choose_spec.1
    have hn : b.Nonempty := ⟨i, hd.choose_spec.2⟩
    have hbd := containingMinimum_of_mem D hDd b hb i hd.choose_spec.2
    have hm : b.min' hn = a.min' (hCn a ha) := Option.some.inj (hbd.symm.trans hci)
    have hab : a = b := by
      ext j
      rw [← containingMinimum_label_iff C hCd a ha (hCn a ha) j,
        ← containingMinimum_label_iff D hDd b hb hn j, hc, hm]
    exact hab.symm ▸ hb
  exact subset_antisymm (hsub hAn hAd hBd h) (hsub hBn hBd hAd h.symm)

/-- Encode each original slot by the minimum of its self-pair and the
minimum of its exterior block. Each family is recovered from its fibers. -/
theorem sublinear_carrier_pattern_count (k : ℕ) :
    Fintype.card (CarrierPattern k) ≤ (k + 1) ^ (2 * k) := by
  classical
  let code (p : CarrierPattern k) (i : Fin k) :=
    (containingMinimum p.pairs i, containingMinimum p.blocks i)
  have hp (p : CarrierPattern k) (A : Finset (Fin k)) (hA : A ∈ p.pairs) : A.Nonempty :=
    Finset.card_pos.mp (by rw [p.pairs_card hA]; decide)
  have hinj : Function.Injective code := by
    intro p q h
    have hpair : containingMinimum p.pairs = containingMinimum q.pairs :=
      funext fun i => congrArg Prod.fst (congrFun h i)
    have hblock : containingMinimum p.blocks = containingMinimum q.blocks :=
      funext fun i => congrArg Prod.snd (congrFun h i)
    apply Subtype.ext
    exact Prod.ext
      (containingMinimum_injective (hp p) (hp q)
        p.property.2.2.2.1 q.property.2.2.2.1 hpair)
      (containingMinimum_injective p.property.2.1 q.property.2.1
        p.property.2.2.2.2.1 q.property.2.2.2.2.1 hblock)
  calc
    _ ≤ Fintype.card (Fin k → Option (Fin k) × Option (Fin k)) :=
      Fintype.card_le_of_injective code hinj
    _ = (k + 1) ^ (2 * k) := by
      simp [← pow_two, pow_mul]

end WP.V5.Spectral
