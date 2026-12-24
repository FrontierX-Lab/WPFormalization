import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneCartierTransportCharts
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneFreshJetOverlap

/-! Both jet multipliers from the actual comparison of the logarithmic lines. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne

open ArbitraryLogarithmic Coefficients TopologicalSpace

namespace Fresh

variable {R D : Type} [CommRing R] [CommRing D] {g n : ℕ}
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g (n + 1))
    (h : HasFiniteGeometricAutomorphisms (actualPrestableSelectedMarks Fin.castSuccEmb F))
    (G : StableMarkedCurveFamily (Spec (CommRingCat.of D)) g (n + 1))
    (k : HasFiniteGeometricAutomorphisms (actualPrestableSelectedMarks Fin.castSuccEmb G))

local notation "L" => actualStableCanonicalLogarithmicLine_arbitraryBase
local notation "C" => actualStableLogarithmicFiniteFrames_arbitraryBase

namespace Transport

variable {F h G k} (a : Transport F h G k) (x : Chart F h) (y : Chart G k)

local notation "v" => target a x y
local notation "P" => coverOf F
local notation "Q" => coverOf G
local notation "A" => ActualStableLogarithmicFiniteFramesArbitraryBase.frame (C F)
local notation "B" => ActualStableLogarithmicFiniteFramesArbitraryBase.frame (C G)
local notation "D₀" => Chart.coefficientRing v

theorem parameter :
    ∃ w : D₀ˣ, a.f.appLE x.U.val (v).U.val (a.left x y) x.t = (v).t * w :=
  parameters (X := F.prestable.curve) (Y := G.prestable.curve)
    (M := L (old F h)) (M' := L F) (N := L (old G k)) (N' := L G)
    (coverOf (old F h)) (C (old F h)).frame P A a.f a.prior a.now
    (coverOf (old G k)) (C (old G k)).frame Q B (C (old F h)).covers (C F).covers
    (inclusionLine F h) (inclusionLine G k) a.natural x.hi x.hj (a.left x y)
    (v).hi (v).hj x.factor (v).factor

def u : D₀ˣ := (a.parameter x y).choose

def w : D₀ˣ := multiplier P A a.f a.now (C F).covers Q B x.hj (a.left x y) (v).hj

def p : Dˣ := Units.map (v).evaluation.toMonoidHom (a.u x y)

def q : Dˣ := Units.map (v).evaluation.toMonoidHom (a.w x y)

theorem zero : (v).evaluation (v).t = 0 := by
  let := (v).algebra
  change (v).t ∈ RingHom.ker (v).evaluation.toRingHom
  rw [(v).kernel]
  exact Ideal.subset_span rfl

end Transport

end Fresh

end WP.AlgebraicGeometry.MarkedCurves.Deligne
