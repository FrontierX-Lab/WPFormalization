import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeSeamSegment

/-! A path in the band ending at a prefix record has the winding determined by its side. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
open FiniteLabelledContour

variable {V : Type} {n N M : ℕ} {c : FiniteLabelledContour V n} {low high : ℤ}
    {i j : Fin n} {r : ℝ}

theorem Reach.dart {d : Dart n}
    (h₀ : high ≤ z c (start c)) (hm : c.contour.pointedLabel none < low)
    (hb : Blocked c.contour n low high M) (hn : N ≤ M)
    (hi : Band c.contour low high (c.dartVertex (dartFlip d)))
    (hj : Band c.contour low high (c.dartVertex d))
    (hs : Reach c.contour n low high N (c.dartVertex (dartFlip d)) r) :
    Reach c.contour n low high (N + 1) (c.dartVertex d) (charge c d + r) := by
  rcases d with ⟨j, b⟩
  have hf : ¬Band c.contour low high none := fun h => hm.not_ge h.1
  cases ht : c.target j with
  | none =>
    cases b <;> simp only [dartVertex, dartFlip, Equiv.coe_fn_mk, Bool.not_false,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte, edgeTarget, ht, Option.map_none] at hi hj
    · exact (hf hi).elim
    · exact (hf hj).elim
  | some i =>
    have he : c.edgeTarget j = some (c.vertex i) := by simp [edgeTarget, ht]
    cases b with
    | false =>
      change Band c.contour low high (c.edgeTarget j) at hi
      change Reach c.contour n low high N (c.edgeTarget j) r at hs
      rw [he] at hi hs
      exact Reach.descend ht h₀ hb hn hi hj hs
    | true =>
      change Band c.contour low high (c.edgeTarget j) at hj
      change Reach c.contour n low high (N + 1) (c.edgeTarget j) _
      rw [he] at hj ⊢
      exact Reach.ascend ht h₀ hb hn hj hi hs

theorem Route.reach {l : List (Dart n)} {x y : Option V} (h : Route c l x y)
    (h₀ : high ≤ z c (start c)) (hm : c.contour.pointedLabel none < low)
    (hb : Blocked c.contour n low high M) (hn : l.length ≤ M)
    (hd : ∀ d ∈ l, Band c.contour low high (c.dartVertex d) ∧
      Band c.contour low high (c.dartVertex (dartFlip d)))
    (hy : Band c.contour low high y) (hs : Side c.contour n low false y) :
    Reach c.contour n low high l.length x (score c l) := by
  induction l generalizing x with
  | nil =>
    rw [Route] at h
    rw [h, score_nil]
    exact Reach.side hs hy
  | cons d l ih =>
    rw [Route] at h
    rw [List.length_cons] at hn
    have ht := ih h.2 (by omega) (fun e he => hd e (List.mem_cons_of_mem _ he))
    rw [List.length_cons, score_cons, ← h.1]
    have hh := hd d List.mem_cons_self
    exact ht.dart h₀ hm hb (by omega) hh.2 hh.1

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
