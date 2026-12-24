import Mathlib

/-! Rerouting along descending radial arcs. An arc reaching a fractional
mesh location can leave a single unresolved edge on the far side. -/

noncomputable section
set_option autoImplicit false
open Finset
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.LimitComparison.Sweep

variable {X : Type*} {n : ℕ} {F : X → Finset ℕ} {forced : X → ℕ → Prop}

/-- Vertices are 0 through n+1 and edges are 0 through n. Start at the
interior vertex i+1. The edge k+1 can be disrupted by a partial final step. -/
def Advance (n : ℕ) (F : X → Finset ℕ) (forced : X → ℕ → Prop) (x : X) (i : ℕ) : Prop :=
  ∃ (k : ℕ) (y : X), i < k ∧ k ≤ n ∧ (k < n → forced y k) ∧
    ∀ e ∈ F y, e = k + 1 ∨ (e ∈ F x ∧ (e ≤ i ∨ k < e))

private theorem extend {i j : ℕ} (_h : i ≤ j) (hj : j < n) {x : X}
    (hx : Advance n F forced x i)
    (hnext : ∀ y r, i < r → r ≤ j → forced y r → Advance n F forced y r) :
    ∃ (k : ℕ) (y : X), j < k ∧ k ≤ n ∧
      ∀ e ∈ F y, e = k + 1 ∨ (e ∈ F x ∧ (e ≤ i ∨ k < e)) := by
  obtain ⟨l, z, hl, hl', hf, hg⟩ := hx
  by_cases hl'' : j < l
  · exact ⟨l, z, hl'', hl', hg⟩
  have hl₀ := le_of_not_gt hl''
  obtain ⟨k, y, hk, hk', he⟩ := extend hl₀ hj (hnext z l hl hl₀ (hf (hl₀.trans_lt hj)))
    (fun u r hr => hnext u r (hl.trans hr))
  refine ⟨k, y, hk, hk', ?_⟩
  intro e hye
  rcases he e hye with he' | ⟨he₀, he₁⟩
  · exact Or.inl he'
  rcases hg e he₀ with h' | ⟨h₁, h₂⟩
  · omega
  exact Or.inr ⟨h₁, by omega⟩
termination_by j - i

theorem no_pair {i j a b : ℕ} {x : X} (hmin : ∀ y, (F x).card ≤ (F y).card)
    (ha : a ∈ F x) (hb : b ∈ F x) (hab : a < b) (hia : i < a)
    (hbj : b ≤ j + 1) (hj : j < n) (hx : Advance n F forced x i)
    (hnext : ∀ y r, i < r → r ≤ j → forced y r → Advance n F forced y r) : False := by
  classical
  obtain ⟨k, y, hk, _, he⟩ := extend (show i ≤ j by omega) hj hx hnext
  have hsub : F y ⊆ insert (k + 1) (((F x).erase a).erase b) := by
    intro e hye
    rcases he e hye with h' | ⟨h₀, h₁⟩
    · exact mem_insert.mpr (Or.inl h')
    exact mem_insert.mpr (Or.inr (mem_erase.mpr
      ⟨by omega, mem_erase.mpr ⟨by omega, h₀⟩⟩))
  have hc := (hmin y).trans ((card_le_card hsub).trans (card_insert_le _ _))
  rw [card_erase_of_mem (mem_erase.mpr ⟨hab.ne', hb⟩), card_erase_of_mem ha] at hc
  have h₂ : 1 < (F x).card := one_lt_card.mpr ⟨a, ha, b, hb, hab.ne⟩
  omega

def reverse (n : ℕ) (F : X → Finset ℕ) (x : X) : Finset ℕ :=
  (F x).image (fun e => n - e)

theorem reverse_card (h : ∀ x e, e ∈ F x → e ≤ n) (x : X) :
    (reverse n F x).card = (F x).card := by
  apply card_image_of_injOn
  intro a ha b hb he
  have ha' := h x a ha
  have hb' := h x b hb
  change n - a = n - b at he
  omega

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.LimitComparison.Sweep
