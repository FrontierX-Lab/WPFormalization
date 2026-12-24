import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeSweep

/-! Four unresolved edges without an exceptional vertex between them would
let a radial rerouting repair at least two at the expense of at most one. -/

noncomputable section
set_option autoImplicit false
open Finset
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.LimitComparison.Sweep

theorem sparse {A B : Finset ℕ}
    (h : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, a < b → b < c → c < d →
      (∀ i, a ≤ i → i < d → i ∉ B) → False) :
    A.card ≤ (B.card + 1) * 3 := by
  let f (e : ℕ) := (B.filter fun i => i < e).card
  have hf (e : ℕ) (_ : e ∈ A) : f e ∈ range (B.card + 1) :=
    mem_range.mpr (Nat.lt_succ_of_le (card_filter_le _ _))
  by_contra! hlt
  obtain ⟨r, _, hr⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to hf
    (show (range (B.card + 1)).card * 3 < A.card by simpa using hlt)
  let S := A.filter (fun e => f e = r)
  have h₄ : 4 ≤ S.card := hr
  let u := S.orderEmbOfCardLe h₄
  have hu (k : Fin 4) : u k ∈ A ∧ f (u k) = r := mem_filter.mp (S.orderEmbOfCardLe_mem h₄ k)
  have hab := u.strictMono (show (0 : Fin 4) < 1 by decide)
  have hbc := u.strictMono (show (1 : Fin 4) < 2 by decide)
  have hcd := u.strictMono (show (2 : Fin 4) < 3 by decide)
  refine h _ (hu 0).1 _ (hu 1).1 _ (hu 2).1 _ (hu 3).1 hab hbc hcd ?_
  intro i hi hi' him
  have hlt' : f (u 0) < f (u 3) := by
    apply card_lt_card
    constructor
    · intro e he
      obtain ⟨he, he'⟩ := mem_filter.mp he
      exact mem_filter.mpr ⟨he, by omega⟩
    · intro hsub
      have hl := (mem_filter.mp (hsub (mem_filter.mpr ⟨him, hi'⟩))).2
      exact not_lt.mpr hi hl
  simp only [(hu 0).2, (hu 3).2, lt_self_iff_false] at hlt'

variable {X : Type*} {n : ℕ} {F : X → Finset ℕ} {right left : X → ℕ → Prop}

theorem count {B : Finset ℕ} {x : X}
    (hn : ∀ y e, e ∈ F y → e ≤ n) (hmin : ∀ y, (F x).card ≤ (F y).card)
    (hmove : ∀ y i, i < n → i ∉ B →
      Advance n F right y i ∨ Advance n (reverse n F) left y (n - 1 - i))
    (hr : ∀ y i, i < n → i ∉ B → right y i → Advance n F right y i)
    (hl : ∀ y i, i < n → n - 1 - i ∉ B → left y i → Advance n (reverse n F) left y i) :
    (F x).card ≤ (B.card + 1) * 3 := by
  apply sparse
  intro a ha b hb c hc d hd hab hbc hcd hB
  have hdn := hn x d hd
  rcases hmove x b (by omega) (hB b hab.le (by omega)) with h | h
  · apply no_pair (j := d - 1) hmin hc hd hcd hbc (by omega) (by omega) h
    exact fun y r h₁ h₂ => hr y r (by omega) (hB r (by omega) (by omega))
  · have hrev (y : X) : (reverse n F x).card ≤ (reverse n F y).card := by
      rw [reverse_card hn, reverse_card hn]
      exact hmin y
    have hrb : n - b ∈ reverse n F x := mem_image.mpr ⟨b, hb, rfl⟩
    have hra : n - a ∈ reverse n F x := mem_image.mpr ⟨a, ha, rfl⟩
    apply no_pair (j := n - 1 - a) hrev hrb hra (by omega) (by omega) (by omega) (by omega) h
    exact fun y r h₁ h₂ => hl y r (by omega) (hB _ (by omega) (by omega))

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.LimitComparison.Sweep
