import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeConeGraph

/-! A side branch forbids descent past its far endpoint. -/

set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width

def Slide {V : Type} (c : CyclicLabelledContour V) (E N : ℕ) (s t : ℕ → ℕ) : Prop :=
  (∀ j ≤ N, s j ≤ E ∧ t j ≤ E ∧ c.corner (s j) = c.corner (t j)) ∧
    ∀ j < N, c.IsSuccessorCorner (t j) (s (j + 1))

def Trap (x : ℤ) (u : Forest) : Prop :=
  ∀ {V : Type} {c : CyclicLabelledContour V} {E a b A N : ℕ} {s t : ℕ → ℕ} {cap : ℤ},
    cap < x → Region c a b cap A u x → Slide c E N s t → InStrip a b N s t →
    c.label (c.corner (s N)) = 0 → t 0 < A → c.label (c.corner (s 0)) ≤ cap + 1 →
    A + 2 * u.numNodes < t N → False

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width
