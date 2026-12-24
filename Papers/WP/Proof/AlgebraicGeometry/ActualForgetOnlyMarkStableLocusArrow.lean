import Papers.WP.Proof.AlgebraicGeometry.ActualStableFamilyOverPullback
import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkStableOpenUniversalProperty

/-! The unchanged locus on the total category of stable one-marked families. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

variable {S U : Scheme.{0}} {g : ℕ}

private abbrev unmark (F : StableMarkedCurveFamily S g 1) :=
  actualPointedPrestableForgetLast (n := 0) F.prestable

/-- Removing the mark from isomorphic families gives equivalent automorphism
groups on each geometric fibre, even away from the stable locus. -/
theorem actualForgetOnlyMarkStableLocus_eq_of_iso {F G : StableMarkedCurveFamily S g 1}
    (e : F ⟶ G) : actualForgetOnlyMarkStableLocus F = actualForgetOnlyMarkStableLocus G := by
  let a : MarkedFamilyIso (unmark F).projection (unmark G).projection
      (unmark F).marks (unmark G).marks := ⟨e.iso, e.hom_over, fun i => Fin.elim0 i⟩
  ext x
  constructor
  · intro h K _ _ f hf
    let b := a.cartesian f (unmark F).section_eq (unmark G).section_eq
    exact b.automorphismEquiv.finite_iff.mp (h K f hf)
  · intro h K _ _ f hf
    let b := a.cartesian f (unmark F).section_eq (unmark G).section_eq
    exact b.automorphismEquiv.finite_iff.mpr (h K f hf)

namespace StableMarkedFamilyOver

variable {F G : StableMarkedFamilyOver U g 1}

/-- This equality works for every Cartesian arrow, with no choice of presentation. -/
theorem unchangedLocus_arrow (a : F ⟶ G) :
    actualForgetOnlyMarkStableLocus F.family =
      a.baseMap ⁻¹' actualForgetOnlyMarkStableLocus G.family := by
  let e := arrowEquiv G F a.baseMap a.ground_eq ⟨a, rfl⟩
  exact (actualForgetOnlyMarkStableLocus_eq_of_iso e).trans
    (actualForgetOnlyMarkStableLocus_cartesian G.family a.baseMap)

/-- A family over the source of a Cartesian arrow stays stable precisely when
the base map takes values in the unchanged locus of the target. -/
theorem unchanged_iff_range (a : F ⟶ G) :
    HasFiniteGeometricAutomorphisms (unmark F.family) ↔
      Set.range a.baseMap ⊆ actualForgetOnlyMarkStableLocus G.family := by
  constructor
  · intro h _ hx
    obtain ⟨t, rfl⟩ := hx
    have ht : t ∈ actualForgetOnlyMarkStableLocus F.family := fun K _ _ f _ => h K f
    rw [unchangedLocus_arrow a] at ht
    exact ht
  · intro h K _ _ f
    let x := f (IsLocalRing.closedPoint K)
    have hx : x ∈ actualForgetOnlyMarkStableLocus F.family := by
      rw [unchangedLocus_arrow a]
      exact h ⟨x, rfl⟩
    exact hx K f rfl

end StableMarkedFamilyOver

end WP.AlgebraicGeometry.MarkedCurves
