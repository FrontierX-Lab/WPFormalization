import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetTailAlong
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetRealDivisors

/-! The derivative divisors of the genuine forgetful map with both marked trivializations. -/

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

variable [∀ i, LocallyOfFiniteType (Y i).ground] [∀ i, LocallyOfFiniteType (Z i).ground]
    {P : Pieces Y (WP.dimension g n)} {Q : Pieces Z (WP.dimension g (n + 1))}
    (hr : 2 < 2 * g + n) (F : Projection (stableSystem hr) Q P) (R : P.Pairs) (S : Q.Pairs)
    {N : ℕ} (V : FiniteCover Q N)

def actualDivisors : Divisors (markedMap hr F R S) :=
  divisors hr F R S (fun t => (F.retained_along hr R S t V).some)
    (fun t => (F.fresh_along hr R S t V).some)

theorem actualDivisors_zero (t : Fin n) (i : Index Z) (z : RealModel (WP.dimension g (n + 1)))
    (hz : z ∈ (realDiagram S).chart i) :
    ((F.actualDivisors hr R S V).sectionAt t).coord i z = 0 ↔
      collides (stableSystem hr) Q i t (complexify _ z) :=
  F.zero_iff hr i t hz

end Projection


end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
