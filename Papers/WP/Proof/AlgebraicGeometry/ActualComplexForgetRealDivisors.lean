import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetDerivativeDisjoint
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetDivisors

/-! Derivative divisors for the actual stabilized family on the germ presentation. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

open WP.Geometry.Prestable WP.Geometry.Cohomology Pieces StableMarkedFamilyOver
open Clutch.Contract Filter
open scoped _root_.Topology ContDiff
local notation "k" => Spec (CommRingCat.of ℂ)

variable {g n d e : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family g (n + 1)}

namespace Projection
open Descent
open Collision (markedLine)
variable [∀ i, LocallyOfFiniteType (Y i).ground] [∀ i, LocallyOfFiniteType (Z i).ground]
    {P : Pieces Y (WP.dimension g n)} {Q : Pieces Z (WP.dimension g (n + 1))}
    (hr : 2 < 2 * g + n) (F : Projection (stableSystem hr) Q P) (R : P.Pairs) (S : Q.Pairs)

def markedMap : MarkedMap S R := ⟨F.realMap R S,F.matches_line R S⟩

def divisors
    (old : ∀ i, SectionAlongZeros (F.derivative R S i) (markedLine S i.succ))
    (fresh : ∀ i, SectionAlongZeros (F.derivative R S i) (markedLine S 0)) :
    Divisors (markedMap hr F R S) where
  sectionAt := F.derivative R S
  disjoint := F.disjoint R hr S
  old := old
  extra := fresh

end Projection

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
