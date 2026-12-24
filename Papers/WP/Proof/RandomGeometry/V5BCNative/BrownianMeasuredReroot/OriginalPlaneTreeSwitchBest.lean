import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeSwitchOrder

/-! A shortest reference traversal gives a common lower bound for every crossing. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
open FiniteLabelledContour

variable {V : Type} {n m : ℕ} {c : FiniteLabelledContour V n}
    {p : c.OppositeCornerPairing} {f y : Dart n → ℝ} {i j k a b : Fin n}
    {l q : List (Dart n)} {u v : Option V}
variable {H Q B L M N D : ℕ} {d e t : Fin n}

def Best (c : FiniteLabelledContour V n) (i : Fin n) (H Q B L : ℕ) : Prop :=
  AtHeight c i Q ∧ Through c i L ∧ L ≤ 2 * Q ∧
    ∀ {a j k : Fin n} {l : List (Dart n)} {M N : ℕ},
      Traversal c l a j k → AtHeight c a M → AtHeight c k N → M ≤ H → N ≤ H →
      L + M + N ≤ l.length + 1 + 2 * Q + B

theorem ReverseGrowth.best (hg : ReverseGrowth c H Q B) (h₀ : z c (start c) = 0)
    (hq : 0 < Q) (hq' : Q ≤ H) (hh : c.contour.minimum ≤ -2 * (H : ℤ)) :
    ∃ i L, Best c i H Q B L := by
  classical
  obtain ⟨i, hi⟩ := first_at_height h₀ hq (by omega)
  have he : Through c i (2 * Q) := Or.inl (by rw [hi.2]; omega)
  have hp : ∃ L, Through c i L := ⟨_, he⟩
  refine ⟨i, Nat.find hp, hi, Nat.find_spec hp, Nat.find_min' hp he, ?_⟩
  intro a j k l M N g ha hk hm hn
  have hj := target_level g.2.1
  have hz : z c j ≤ z c (start c) := by
    rw [hk.2, CyclicLabelledContour.pointedLabel] at hj
    omega
  obtain ⟨L, hl, hL⟩ := hg.match_cost h₀ hq hq' hh hi ha g.2.1 g.2.2.1 hz hk hm hn
    g.2.2.2.1 g.2.2.2.2
  have := Nat.find_min' hp hl
  omega

theorem Best.reference (h : Best c i H Q B L) (hl : L < 2 * Q) :
    ∃ (q : List (Dart n)) (d e : Fin n) (D : ℕ),
      Traversal c q i d e ∧ AtHeight c e D ∧ D < 2 * Q ∧
      (q.length : ℤ) + 1 + |(D : ℤ) - Q| ≤ L := by
  refine normalize_reference ?_ h.1 hl
  rcases h.2.1 with he | he
  · rw [h.1.2] at he
    omega
  exact he

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
