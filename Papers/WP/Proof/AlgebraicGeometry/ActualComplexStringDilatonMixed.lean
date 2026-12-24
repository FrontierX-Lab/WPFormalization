import Papers.WP.Proof.AlgebraicGeometry.ActualComplexStringDilatonPairings
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCotangent

/-! Pure intersections on the stable moduli atlas satisfy the two forgetful identities. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Collision

open WP.External.TopPairing Pieces


variable {g n M N : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family g (n + 1)}
    [∀ i, LocallyOfFiniteType (Y i).ground] [∀ j, LocallyOfFiniteType (Z j).ground]
    {P : Pieces Y (WP.dimension g n)} {Q : Pieces Z (WP.dimension g (n + 1))}
    {R : P.Pairs} {S : Q.Pairs}
    (F : OpenSmoothChartMap (realDiagram S) (realDiagram R))


open StableReal.Joint
variable (U : FiniteCover P N) (V : FiniteCover Q M)
    (a : AtlasUnion.Connections R) (b : AtlasUnion.Connections S)

theorem stable_succ (hr : 2 < 2 * g + n) : 2 < 2 * g + (n + 1) := by omega

variable (D : Divisors F) (hY : StableMarkedFamilyOver.chartAtlas Y)
    (hZ : StableMarkedFamilyOver.chartAtlas Z) (hr : 2 < 2 * g + n)

include hY hZ D

theorem string (hs : ∀ i, HasDegree F U V (exceptionConnection a b F i) 1) (d : Fin n → ℕ) :
    actualMixed (stable_succ hr) 0 (prepend 0 d) =
      ∑ i, if d i = 0 then 0 else actualMixed hr 0 (lower d i) := by
  rw [actualMixed_cotangent _ S hZ V b,string_pairing F U V a b D hr hs]
  simp_rw [actualMixed_cotangent hr R hY U a]

include a in
theorem dilaton (hd : HasDegree F U V (b 0) (2 * (g : ℝ) - 2 + n))
    (d : Fin n → ℕ) :
    actualMixed (stable_succ hr) 0 (prepend 1 d) =
      (2 * (g : ℝ) - 2 + n) * actualMixed hr 0 d := by
  rw [actualMixed_cotangent _ S hZ V b,actualMixed_cotangent hr R hY U a]
  exact dilaton_pairing F U V a b D hr hd d

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Collision
