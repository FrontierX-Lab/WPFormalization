import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeSwitchBest

/-! Exchange the two route tails at any common vertex and preserve total length. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
open FiniteLabelledContour

variable {V : Type} {n m : ℕ} {c : FiniteLabelledContour V n}
    {p : c.OppositeCornerPairing} {f y : Dart n → ℝ} {i j k a b : Fin n}
    {l q : List (Dart n)} {u v : Option V}
variable {H Q B L M N D : ℕ} {d e t : Fin n}

theorem plain.take_parts {r s : List (Dart n)} (h : plain c (r ++ s)) :
    plain c r ∧ plain c s :=
  ⟨fun d hd => h d (List.mem_append_left _ hd), fun d hd => h d (List.mem_append_right _ hd)⟩

theorem Traversal.splice (g : Traversal c l a j k) (r : Traversal c q i d e)
    (p : c.OppositeCornerPairing) (hn : n = 2 * m) (hv : Nat.card V = m + 1)
    (ht : (z c a ≥ z c i ∧ z c k < z c e) ∨ (z c a ≤ z c i ∧ z c k > z c e)) :
    ∃ u v, Traversal c u a d e ∧ Traversal c v i j k ∧
      u.length + v.length = l.length + q.length := by
  obtain ⟨_, ⟨a₁, a₂, rfl, ha₁, ha₂⟩, ⟨b₁, b₂, rfl, hb₁, hb₂⟩⟩ := g.intersects r p hn hv ht
  obtain ⟨h₁, h₂⟩ := g.2.2.2.1.take_parts
  obtain ⟨h₃, h₄⟩ := r.2.2.2.1.take_parts
  exact ⟨a₁ ++ b₂, b₁ ++ a₂,
    ⟨g.1, r.2.1, r.2.2.1, h₁.append h₄, ha₁.append hb₂⟩,
    ⟨r.1, g.2.1, g.2.2.1, h₃.append h₂, hb₁.append ha₂⟩,
    by simp only [List.length_append]; omega⟩

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
