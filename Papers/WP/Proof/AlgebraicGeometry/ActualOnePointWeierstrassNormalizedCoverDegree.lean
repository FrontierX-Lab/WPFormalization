import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassFiniteCover
import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteSchemeFundamentalCycle

/-! The actual normalization cover has degree 24 on its original scheme
fibres, with their local Artin lengths at the possible branch points. -/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry WP.AlgebraicGeometry

namespace WP.AlgebraicGeometry.MarkedCurves

/-- Compute the degree of the intrinsic fundamental cycle of the original
simultaneous root scheme, with its scheme multiplicities. -/
theorem actualWeierstrassPowerCover_fundamentalCycle_degree
    (K : Type) [Field K] (a b : K) :
    letI : Module.Finite K (ActualWeierstrassPowerCover a b) :=
      Module.Finite.of_basis (actualWeierstrassPowerCover_basis a b)
    let p := actualAffineFieldMap K (ActualWeierstrassPowerCover a b)
    actualProperCycleDegree p (actualFiniteSchemeFundamentalCycle p) = 24 := by
  let : Module.Finite K (ActualWeierstrassPowerCover a b) :=
    Module.Finite.of_basis (actualWeierstrassPowerCover_basis a b)
  change actualProperCycleDegree (actualAffineFieldMap K (ActualWeierstrassPowerCover a b))
    (actualFiniteSchemeFundamentalCycle
      (actualAffineFieldMap K (ActualWeierstrassPowerCover a b))) =
      (24 : ℤ)
  rw [actualFiniteSchemeFundamentalCycle_affine, actualFiniteFieldFundamentalCycle_degree,
    actualWeierstrassPowerCover_finrank]
  rfl

/-- On either normalized coefficient chart the actual scheme fibre has
positive degree 24, including where the other coefficient vanishes. -/
theorem actualWeierstrassNormalizedCover_fundamentalCycle_degree
    (K : Type) [Field K] (c : K) :
    (letI : Module.Finite K (ActualWeierstrassPowerCover (1 : K) c) :=
        Module.Finite.of_basis (actualWeierstrassPowerCover_basis 1 c)
      let p := actualAffineFieldMap K (ActualWeierstrassPowerCover (1 : K) c)
      actualProperCycleDegree p (actualFiniteSchemeFundamentalCycle p) = 24) ∧
    (letI : Module.Finite K (ActualWeierstrassPowerCover c (1 : K)) :=
        Module.Finite.of_basis (actualWeierstrassPowerCover_basis c 1)
      let p := actualAffineFieldMap K (ActualWeierstrassPowerCover c (1 : K))
      actualProperCycleDegree p (actualFiniteSchemeFundamentalCycle p) = 24) :=
  ⟨actualWeierstrassPowerCover_fundamentalCycle_degree K 1 c,
    actualWeierstrassPowerCover_fundamentalCycle_degree K c 1⟩

end WP.AlgebraicGeometry.MarkedCurves
