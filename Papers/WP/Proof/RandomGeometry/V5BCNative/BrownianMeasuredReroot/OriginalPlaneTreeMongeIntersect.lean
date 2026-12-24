import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeMongeSuffix

/-! Alternating endpoints force an intersection in the unwrapped part of the graph. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
open FiniteLabelledContour

variable {V : Type} {n m : ℕ} {c : FiniteLabelledContour V n}
    {p : c.OppositeCornerPairing} {f y : Dart n → ℝ} {i j k a b : Fin n}
    {l q : List (Dart n)} {u v : Option V}

theorem Traversal.intersects {d : Fin n} (g : Traversal c l a j k)
    (t : Traversal c q b d i) (p : c.OppositeCornerPairing)
    (hn : n = 2 * m) (hv : Nat.card V = m + 1)
    (ht : (z c a ≥ z c b ∧ z c k < z c i) ∨ (z c a ≤ z c b ∧ z c k > z c i)) :
    ∃ w, Occurs c l (vertex c a) (vertex c j) w ∧ Occurs c q (vertex c b) (vertex c d) w := by
  by_contra! hh
  have hu (w : Option V) (hw : Occurs c q (vertex c b) (vertex c d) w) :
      ¬ Occurs c l (vertex c a) (vertex c j) w := fun he => hh w he hw
  have hx : z c a ≠ z c b := by
    intro he
    obtain rfl := first_unique g.1 t.1 he
    exact hu _ t.2.2.2.2.occurs_start g.2.2.2.2.occurs_start
  have hz : z c k ≠ z c i := by omega
  obtain ⟨f, y, h, hy⟩ := g.potential p hn hv
  obtain ⟨e, he, h₁⟩ := g.entry h hy t.1 (hu _ t.2.2.2.2.occurs_start)
  obtain ⟨e', he', h₂⟩ := g.departure h hy t.2.1 t.2.2.1 hz
  have hb := hy.constant c p hn hv none (g.bottom h hy) e e' he he'
  have hf := hy.follow hn hv t.2.2.2.2 t.2.2.2.1 fun w hw => g.clear h (hu w hw)
  have hm : levelFlag (z c a) (z c b) = levelFlag (z c k) (z c i) := by
    rw [← h₁, ← h₂, hb, hf]
  unfold levelFlag at hm
  split at hm <;> split at hm <;> first | omega | norm_num at hm

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
