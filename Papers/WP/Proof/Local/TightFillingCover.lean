import Papers.WP.Proof.Local.TightFillingPlane

/-! Equivariant filling, allowing unfilled punctures in the target. -/

noncomputable section
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.GenuineChildCut.TightFill
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.Joint
open WP.V5.Local.BasedCarrier WP.V5.Local.ConformalWitness.ScreenedFiniteCap
open WP.Geometry.HyperbolicModel.Axial.Classification

structure Cover (Λ Δ : SurfaceGroup) where
  deck : Deck Λ →* Deck Δ
  develop : C(ℍ, ℍ)
  onto : Function.Surjective deck
  equivariant : ∀ (d : Deck Λ) (z : ℍ),
    develop ((d : PSL2) • z) = (deck d : PSL2) • develop z
  fibre : ∀ z w, develop z = develop w → ∃ d : Deck Λ, deck d = 1 ∧ (d : PSL2) • z = w

def Plane.cover {Λ Δ : SurfaceGroup} (M : Plane Λ Δ) : Cover Λ Δ :=
  ⟨M.deck, M.develop, M.onto, M.equivariant, M.fibre⟩

end WP.V5.GenuineChildCut.TightFill
