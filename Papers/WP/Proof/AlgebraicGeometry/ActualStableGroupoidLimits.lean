import Papers.WP.Proof.AlgebraicGeometry.ActualStableAffineLimitPresentation
import Papers.WP.Proof.AlgebraicGeometry.ActualStableFiniteTypeTests

/-! The full stable moduli groupoid is limit preserving on complex affine schemes. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves

variable {g n : ℕ}

/-- Over each complex algebra the objects have finite models and the
arrows are exactly the filtered colimit of the isomorphisms. -/
theorem stableGroupoid_finitePresentation (hr : 2 < 2 * g + n) :
    ActualStableFinitePresentation g n :=
  actualStableFinitePresentation hr (actualGenericStableOpen_of_range hr)

/-- The result applies to all cofiltered affine diagrams. Transition
homomorphisms of the coordinate rings need not be injective. -/
theorem stableGroupoid_preservesLimits (hr : 2 < 2 * g + n)
    {I : Type} [Category.{0} I] [IsCofiltered I]
    (D : I ⥤ Scheme.{0}) [∀ i, IsAffine (D.obj i)] (c : Cone D)
    (t : D ⟶ (Functor.const I).obj (Spec (CommRingCat.of ℂ)))
    (q : c.pt ⟶ Spec (CommRingCat.of ℂ)) (hq : ∀ j, c.π.app j ≫ t.app j = q)
    (hc : IsLimit c) :
    ActualStableAffineLimitPresentation D c g n :=
  actualStableAffineLimitPresentation D c t q hq hc hr (actualGenericStableOpen_of_range hr)

end WP.AlgebraicGeometry.MarkedCurves
