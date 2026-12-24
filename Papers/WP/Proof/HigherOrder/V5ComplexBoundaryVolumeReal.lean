import Papers.WP.Proof.External.WeilPeterssonGeometry
import Mathlib

set_option autoImplicit false
noncomputable section
universe u v
namespace WP.HigherOrder.V5
open scoped BigOperators

/-- The literal cohomological polynomial at physical complex boundary lengths.
Its realization by a real volume remains conditional on the existing G. -/
def actualComplexBoundaryVolume {P : PsiTheory} (G : External.WeilPeterssonGeometry.{u,v} P)
    (g n : ℕ) (L : Fin n → ℂ) : ℂ :=
  ∑ d ∈ degreeTuples g n, (External.geometricBracket (G.classes g n) d:ℂ)*
    ∏ i, L i^(2*d i)/((4:ℂ)^(d i)*((2*d i+1).factorial:ℂ))

lemma complexBoundaryVolume_real_proved {P : PsiTheory}
    (G : External.WeilPeterssonGeometry.{u,v} P) (g n : ℕ) (hs : Stable g n)
    (L : Fin n → ℝ) (hL : ∀ i, 0 ≤ L i) :
    actualComplexBoundaryVolume G g n (fun i => (L i:ℂ)) = (External.wpVolume G g n L:ℂ) := by
  unfold External.wpVolume
  rw [G.volume_polynomial g n L hs hL]
  unfold actualComplexBoundaryVolume
  push_cast
  rfl

end WP.HigherOrder.V5
