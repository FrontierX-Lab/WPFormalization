import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeFlowExact

/-! The signed number of seam crossings in a circulation away from
the endpoints is a difference of two face values. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
open FiniteLabelledContour

variable {V : Type} {n m : ℕ} (c : FiniteLabelledContour V n) (f : Dart n → ℝ)

def start : Fin n := ⟨0, c.size_pos⟩

def winding : ℝ := ∑ i ∈ layers c (z c (start c)), f (i, false)

def interior : Prop := ∀ d, c.dartVertex d = origin c ∨ c.dartVertex d = none → f d = 0

variable {c f} {p : c.OppositeCornerPairing} {y : Dart n → ℝ}

theorem Potential.telescope (h : Potential c p f y) {j : Fin n} (hj : first c j) :
    ∃ v, c.dartVertex v = none ∧
      (∑ i ∈ layers c (z c j), f (i, false)) = y (j, true) - y v := by
  cases he : c.target j with
  | none =>
    have hl : layers c (z c j) = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro k hk
      obtain ⟨⟨i, hi, _⟩, hz⟩ := mem_layers.mp hk
      have hm : z c j = c.contour.minimum := (c.target_eq_none_iff j).mp he
      have hv : c.contour.minimum ≤ z c i := c.contour.minimum_le (c.vertex i)
      have ht := target_level hi
      omega
    exact ⟨(j, true), by simp [dartVertex, edgeTarget, he], by simp [hl]⟩
  | some i =>
    obtain ⟨hi, ht⟩ := target_first hj he
    obtain ⟨v, hv, hs⟩ := Potential.telescope h ht
    refine ⟨v, hv, ?_⟩
    rw [layers_decompose hj he, Finset.sum_union (layers_disjoint hj he), h.block he, hs]
    ring
termination_by n - j.val
decreasing_by omega

theorem Potential.winding (h : Potential c p f y) (hn : n = 2 * m)
    (hv : Nat.card V = m + 1) (hf : interior c f)
    (a b : Dart n) (ha : c.dartVertex a = origin c) (hb : c.dartVertex b = none) :
    Flux.winding c f = y a - y b := by
  have hs : first c (start c) := by intro k hk; have : k.val < 0 := hk; omega
  obtain ⟨v, h₁, h₂⟩ := h.telescope hs
  have h₃ := h.constant c p hn hv (origin c) (fun d hd => hf d (Or.inl hd))
    (firstDart c) a (firstDart_vertex c) ha
  have h₄ := h.constant c p hn hv none (fun d hd => hf d (Or.inr hd)) v b h₁ hb
  have h₅ : y (firstDart c) - y (start c, true) = 0 :=
    (h.2 (firstDart c)).trans (hf _ (Or.inl (firstDart_vertex c)))
  rw [Flux.winding, h₂, ← h₄, ← h₃, sub_eq_zero.mp h₅]

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
