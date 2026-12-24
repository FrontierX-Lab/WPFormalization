import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreePortInterior

/-! Paths with arbitrary changes of corner at visited vertices transfer to the child graph. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
open FiniteLabelledContour

variable {V U : Type} {n : ℕ} {c : FiniteLabelledContour V n}
    {C : CyclicLabelledContour U} {A : ℕ} {shift : ℤ} {i j k : Fin n}
variable {u v P : ℕ} {s t : ℕ → ℕ}

def Inside (C : CyclicLabelledContour U) (A n P : ℕ) (s t : ℕ → ℕ) : Prop :=
  (∀ j ≤ P, A ≤ s j ∧ s j < A + n ∧ A ≤ t j ∧ t j < A + n ∧
    C.corner (s j) = C.corner (t j)) ∧
    ∀ j < P, C.IsSuccessorCorner (t j) (s (j + 1)) ∨
      C.IsSuccessorCorner (s (j + 1)) (t j)

theorem ordinary_single (ht : c.target i = some j) (hij : i < j) :
    ∃ p : List (Dart n), plain c p ∧ Route c p (vertex c i) (vertex c j) ∧ p.length = 1 := by
  refine ⟨[(i, false)], ?_, prepend_target ht (by rw [Route]; rfl), rfl⟩
  exact (plain.nil c).cons ht hij

theorem Window.index_edge (h : Window C A shift c)
    (hu : A ≤ u) (hu' : u < A + n) (hv : A ≤ v) (hv' : v < A + n)
    (he : C.IsSuccessorCorner u v ∨ C.IsSuccessorCorner v u) :
    ∃ p : List (Dart n), plain c p ∧
      Route c p (vertex c (index c A u)) (vertex c (index c A v)) ∧ p.length = 1 := by
  rcases he with he | he
  · obtain ⟨ht, hij⟩ := h.index_target hu hv' he
    exact ordinary_single ht hij
  obtain ⟨ht, hij⟩ := h.index_target hv hu' he
  obtain ⟨p, hp, hr, hl⟩ := ordinary_single ht hij
  exact ⟨back p, hp.back, hr.reverse, by rw [back_length, hl]⟩

theorem Window.index_path (h : Window C A shift c) (hi : Inside C A n P s t) :
    ∃ p : List (Dart n), plain c p ∧
      Route c p (vertex c (index c A (s 0))) (vertex c (index c A (t P))) ∧ p.length = P := by
  induction P with
  | zero =>
    obtain ⟨ha, hb, hd, he, hf⟩ := hi.1 0 le_rfl
    exact ⟨[], plain.nil _, by rw [Route]; exact h.index_eq ha hb hd he hf, rfl⟩
  | succ P ih =>
    obtain ⟨p, hp, hr, hl⟩ := ih ⟨fun j hj => hi.1 j (by omega), fun j hj => hi.2 j (by omega)⟩
    obtain ⟨_, _, ha, hb, _⟩ := hi.1 P (by omega)
    obtain ⟨hc, hd, he, hf, hg⟩ := hi.1 (P + 1) le_rfl
    obtain ⟨q, hq, hu, hv⟩ := h.index_edge ha hb hc hd (hi.2 P (by omega))
    rw [h.index_eq hc hd he hf hg] at hu
    refine ⟨p ++ q, ?_, hr.append hu, by rw [List.length_append, hl, hv]⟩
    intro d hmem
    exact (List.mem_append.mp hmem).elim (hp d) (hq d)

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
