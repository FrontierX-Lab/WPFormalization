import Papers.WP.Proof.Local.WeilPetersson.GeodesicCut
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.DeckParabolicCharacterization
import Papers.WP.Proof.Geometry.HyperbolicClassification

/-! The equivariant developing map from the punctured to the closed surface. -/

noncomputable section
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.GenuineChildCut.TightFill
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.Joint
open WP.V5.Local.BasedCarrier WP.V5.Local.ConformalWitness.ScreenedFiniteCap
open WP.Geometry.HyperbolicModel.Axial.Classification

structure Plane (Λ Δ : SurfaceGroup) where
  deck : Deck Λ →* Deck Δ
  develop : C(ℍ, ℍ)
  onto : Function.Surjective deck
  equivariant : ∀ (d : Deck Λ) (z : ℍ),
    develop ((d : PSL2) • z) = (deck d : PSL2) • develop z
  fibre : ∀ z w, develop z = develop w → ∃ d : Deck Λ, deck d = 1 ∧ (d : PSL2) • z = w
  hyperbolic : ∀ d : Deck Δ, d ≠ 1 → 0 < physicalLength (d : PSL2)

theorem closed_positive {Δ : SurfaceGroup} (Q : PeripheralSystem Δ 0) (d : Deck Δ) (hd : d ≠ 1) :
    0 < physicalLength (d : PSL2) := by
  have ha : IsAxial (d : PSL2) := by
    by_contra hn
    obtain ⟨i,_⟩ := (Q.complete d).mp ((parabolic_iff_not_axial_of_deck Δ d d.property
      (fun h => hd (Subtype.ext h))).mpr hn)
    exact Fin.elim0 i
  obtain ⟨a, he⟩ := QuotientGroup.mk_surjective (d : PSL2)
  rw [← he] at ha ⊢
  change 0 < WP.Geometry.HyperbolicModel.Axial.translationLength a
  rw [translationLength_eq_arcosh a ((isAxial_mk_iff a).mp ha)]
  have h := (isAxial_mk_iff a).mp ha
  exact mul_pos (by norm_num) (Real.arcosh_pos (by linarith))

end WP.V5.GenuineChildCut.TightFill
