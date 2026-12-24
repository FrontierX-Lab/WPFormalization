import Papers.WP.Proof.AlgebraicGeometry.ActualComplexAtlasUnionChern
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFullInclusionMixed

/-! Atlas independence for integrals of products of actual cotangent classes. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.AtlasUnion

variable {g n d : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family g n}
  {P : Pieces Y d} {Q : Pieces Z d}


variable (R : P.Pairs) (S : Q.Pairs) (h : StableMarkedFamilyOver.chartAtlas Y)
    (k : StableMarkedFamilyOver.chartAtlas Z) (hr : 2 < 2 * g + n)

open Pieces

variable [∀ i, LocallyOfFiniteType (Y i).ground] [∀ j, LocallyOfFiniteType (Z j).ground]
    {N M : ℕ}

/-- Integrate the product of the Chern classes on the chosen presentation. -/
def cotangent (U : FiniteCover P N) (a : Connections R) (e : Fin n → ℕ) : ℝ :=
  FullInclusion.degree R U (classes R a) e

include h k hr in
theorem cotangent_eq (U : FiniteCover P N) (V : FiniteCover Q M)
    (a : Connections R) (b : Connections S) (e : Fin n → ℕ) :
    cotangent R U a e = cotangent S V b e := by
  let W := (left_full R S h k hr).push U
  let c := common R S h k hr U
  exact ((left_full R S h k hr).mixed_eq U W _ _ (left_psi R S h k hr a c) e).trans
    ((right_full R S h k hr).mixed_eq V W _ _ (right_psi R S h k hr b c) e).symm

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.AtlasUnion
