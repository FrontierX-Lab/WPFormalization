import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeTrapProof

/-! A side branch forbids descent past its far endpoint. -/

set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width

def DeepTrap (x : ℤ) (u : Forest) : Prop :=
  ∀ {V : Type} {c : CyclicLabelledContour V} {E a b A N : ℕ} {s t : ℕ → ℕ} {cap : ℤ},
    cap ≤ x - 4096 → Region c a b cap A u x → Slide c E N s t → InStrip a b N s t →
    c.label (c.corner (s N)) = 0 → t 0 < A → c.label (c.corner (s 0)) ≤ cap + 1 →
    A + 2 * u.numNodes < t N → False

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width
