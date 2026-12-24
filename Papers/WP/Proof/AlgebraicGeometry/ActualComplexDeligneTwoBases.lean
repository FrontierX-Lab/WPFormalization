import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneRelatedDisplays

/-! The two low power frames suffice to lift an arbitrary fibre symbol on the target. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.Geometry.Cohomology WP.Geometry.GroundSections
open Filter
open scoped _root_.Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.Split.Vanishing

open ArbitraryLogarithmic ComplexEtale
local notation:max "pt " K:max => Spec (CommRingCat.of K)

open Deligne.Symbol

variable {R T : Type} [CommRing R] [CommRing T] {g n a b i j : ℕ}
    {F : StableMarkedCurveFamily (pt R) g n} {G : StableMarkedCurveFamily (pt T) g n}

theorem lift_from_two_bases (φ : R →+* T) (σ : ringOf F →+* ringOf G)
    (hs : ∀ i, σ (algebraMap R (ringOf F) i) = algebraMap T (ringOf G) (φ i))
    {x : SectionBasis F 2 i} {y : SectionBasis G 2 i} (h₂ : ∀ r, σ (x.val r) = y.val r)
    {x' : SectionBasis F 3 j} {y' : SectionBasis G 3 j} (h₃ : ∀ r, σ (x'.val r) = y'.val r)
    (hz : Function.Surjective φ) {X : Triple G} (D : Data X a b) :
    ∃ v : PowerPair F, σ v.cubic.val = D.cubic.eqn ∧ σ v.quad.val = D.quad.eqn := by
  obtain ⟨c,hc,ec⟩ := (grade_specialization φ σ hs h₃).2 hz _ D.cubic.grade
  obtain ⟨q,hq,eq⟩ := (grade_specialization φ σ hs h₂).2 hz _ D.quad.grade
  exact ⟨⟨⟨c,hc⟩,⟨q,hq⟩⟩,ec,eq⟩

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Split.Vanishing
