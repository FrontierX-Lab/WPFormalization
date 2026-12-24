import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Papers.WP.Proof.AlgebraicGeometry.ActualSplitConductorBranchFibre

/-! The two actual rational branches of the split conductor as scheme morphisms. -/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory

namespace WP.AlgebraicGeometry.MarkedCurves

universe u

variable {C K : Type u} [CommRing C] [Field K]

private abbrev originDiagram : Spec (CommRingCat.of (C × C)) ⟶ Spec (CommRingCat.of C) :=
  Spec.map (CommRingCat.ofHom actualSplitConductorDiagonal)

private abbrev schemeFibre (origin : C →+* K) :=
  { branch : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of (C × C)) //
    branch ≫ originDiagram = Spec.map (CommRingCat.ofHom origin) }

private def branchFibreAffineEquiv (origin : C →+* K) :
    SplitConductorBranchFibre origin ≃ schemeFibre origin where
  toFun p := ⟨Spec.map (CommRingCat.ofHom p.val), by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, p.property]⟩
  invFun q := ⟨(Spec.preimage q.val).hom, by
    have h : CommRingCat.ofHom actualSplitConductorDiagonal ≫ Spec.preimage q.val =
        CommRingCat.ofHom origin := by
      apply Spec.map_injective
      rw [Spec.map_comp, Spec.map_preimage]
      exact q.property
    exact congrArg CommRingCat.Hom.hom h⟩
  left_inv p := by
    apply Subtype.ext
    have h : Spec.preimage (Spec.map (CommRingCat.ofHom p.val)) = CommRingCat.ofHom p.val :=
      Spec.preimage_map (CommRingCat.ofHom p.val)
    exact congrArg CommRingCat.Hom.hom h
  right_inv q := Subtype.ext (Spec.map_preimage _)

/-- The original split branch conductor, pulled back to a rational origin,
has the two actual rational points of its two open and closed branches. -/
def actualSplitConductorSchemeFibreEquiv (origin : C →+* K) :
    Bool ≃ { branch : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of (C × C)) //
      branch ≫ Spec.map (CommRingCat.ofHom actualSplitConductorDiagonal) =
        Spec.map (CommRingCat.ofHom origin) } :=
  (splitConductorBranchFibreEquiv origin).trans (branchFibreAffineEquiv origin)

end WP.AlgebraicGeometry.MarkedCurves
