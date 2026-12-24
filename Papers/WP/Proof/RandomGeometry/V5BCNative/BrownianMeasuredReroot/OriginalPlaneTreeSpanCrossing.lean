import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeSpanRadius

/-! The cost of a traversal includes the two boundary distances to the requested level. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
open FiniteLabelledContour

variable {V : Type} {n : ℕ} (c : FiniteLabelledContour V n) (i : Fin n)

def Span (L : ℤ) : Prop :=
  ∃ (a j k : Fin n) (p : List (Dart n)), first c a ∧ c.target j = some k ∧ k < j ∧
    z c j ≤ z c (start c) ∧ plain c p ∧ Route c p (vertex c a) (vertex c j) ∧
    offset c i (vertex c a) + p.length + 1 + offset c i (vertex c k) ≤ L

def FromLeft (x : Option V) (L : ℤ) : Prop :=
  ∃ (a : Fin n) (p : List (Dart n)), first c a ∧ plain c p ∧ Route c p x (vertex c a) ∧
    (p.length : ℤ) + offset c i (vertex c a) ≤ L

def FromRight (x : Option V) (L : ℤ) : Prop :=
  ∃ (j k : Fin n) (p : List (Dart n)), c.target j = some k ∧ k < j ∧ z c j ≤ z c (start c) ∧
    plain c p ∧ Route c p x (vertex c j) ∧
    (p.length : ℤ) + 1 + offset c i (vertex c k) ≤ L

def TraceSide (x : Option V) (L : ℤ) (r : ℝ) : Prop :=
  Span c i (L + offset c i x) ∨ (r = 0 ∧ FromLeft c i x L) ∨ (r = 1 ∧ FromRight c i x L)

variable {c i} {x : Option V} {L M : ℤ} {j k : Fin n}

theorem Span.mono (h : Span c i L) (hm : L ≤ M) : Span c i M := by
  obtain ⟨a, j, k, p, ha, ht, hk, hz, hp, hr, he⟩ := h
  exact ⟨a, j, k, p, ha, ht, hk, hz, hp, hr, he.trans hm⟩

theorem FromRight.hit (h : FromRight c i (vertex c k) L) (hk : first c k) :
    Span c i (L + offset c i (vertex c k)) := by
  obtain ⟨a, b, p, ha, hb, hz, hp, hr, he⟩ := h
  exact ⟨k, a, b, p, hk, ha, hb, hz, hp, hr, by omega⟩

theorem FromLeft.hit (h : FromLeft c i (vertex c j) L) (ht : c.target j = some k)
    (hk : k < j) (hz : z c j ≤ z c (start c)) :
    Span c i (L + 1 + offset c i (vertex c k)) := by
  obtain ⟨a, p, ha, hp, hr, he⟩ := h
  exact ⟨a, j, k, back p, ha, ht, hk, hz, hp.back, hr.reverse, by rw [back_length]; omega⟩

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
