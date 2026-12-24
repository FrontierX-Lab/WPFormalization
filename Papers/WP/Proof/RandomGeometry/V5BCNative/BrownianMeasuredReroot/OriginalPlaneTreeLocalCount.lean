import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeSweepCount

/-! Use the return test only on the interior of a mesh. The new final
position of a rerouting may lie past the end of the interior block. -/

noncomputable section
set_option autoImplicit false
open Finset
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.LimitComparison.Sweep

variable {X : Type*} {n m : ℕ} {F : X → Finset ℕ} {right left : X → ℕ → Prop}

def restrict (n m : ℕ) (F : X → Finset ℕ) (x : X) : Finset ℕ :=
  (F x).filter fun i => m ≤ i ∧ i + m ≤ n

theorem restrict_advance {x : X} {i : ℕ} (h : Advance n F right x i) (m : ℕ) :
    Advance n (restrict n m F) right x i := by
  obtain ⟨k, y, hi, hn, hf, hg⟩ := h
  refine ⟨k, y, hi, hn, hf, ?_⟩
  intro e he
  obtain ⟨he, hact⟩ := mem_filter.mp he
  exact (hg e he).imp_right (fun h => ⟨mem_filter.mpr ⟨h.1, hact⟩, h.2⟩)

theorem restrict_reverse (h : ∀ x e, e ∈ F x → e ≤ n) :
    reverse n (restrict n m F) = restrict n m (reverse n F) := by
  funext x
  ext e
  constructor
  · intro he
    obtain ⟨j, hj, rfl⟩ := mem_image.mp he
    obtain ⟨hj, hl, hr⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨mem_image.mpr ⟨j, hj, rfl⟩, by omega⟩
  · intro he
    obtain ⟨he, hl, hr⟩ := mem_filter.mp he
    obtain ⟨j, hj, rfl⟩ := mem_image.mp he
    have := h x j hj
    exact mem_image.mpr ⟨j, mem_filter.mpr ⟨hj, by omega⟩, rfl⟩

theorem interior_count {B : Finset ℕ} {x : X}
    (hn : ∀ y e, e ∈ F y → m ≤ e ∧ e + m ≤ n)
    (hmin : ∀ y, (F x).card ≤ (F y).card)
    (hmove : ∀ y i, m ≤ i → i + m < n → i ∉ B →
      Advance n F right y i ∨ Advance n (reverse n F) left y (n - 1 - i))
    (hr : ∀ y i, m ≤ i → i + m < n → i ∉ B → right y i → Advance n F right y i)
    (hl : ∀ y i, m ≤ i → i + m < n → n - 1 - i ∉ B → left y i →
      Advance n (reverse n F) left y i) :
    (F x).card ≤ (B.card + 1) * 3 := by
  apply sparse
  intro a ha b hb c hc d hd hab hbc hcd hB
  have ham := (hn x a ha).1
  have hdn := (hn x d hd).2
  rcases hmove x b (by omega) (by omega) (hB b hab.le (by omega)) with h | h
  · apply no_pair (j := d - 1) hmin hc hd hcd hbc (by omega) (by omega) h
    exact fun y r h₁ h₂ => hr y r (by omega) (by omega) (hB r (by omega) (by omega))
  · have hn' (y : X) (e : ℕ) (he : e ∈ F y) : e ≤ n := by
      have := (hn y e he).2
      omega
    have hrev (y : X) : (reverse n F x).card ≤ (reverse n F y).card := by
      rw [reverse_card hn', reverse_card hn']
      exact hmin y
    have hrb : n - b ∈ reverse n F x := mem_image.mpr ⟨b, hb, rfl⟩
    have hra : n - a ∈ reverse n F x := mem_image.mpr ⟨a, ha, rfl⟩
    apply no_pair (j := n - 1 - a) hrev hrb hra (by omega) (by omega) (by omega) (by omega) h
    exact fun y r h₁ h₂ => hl y r (by omega) (by omega) (hB _ (by omega) (by omega))

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.LimitComparison.Sweep
