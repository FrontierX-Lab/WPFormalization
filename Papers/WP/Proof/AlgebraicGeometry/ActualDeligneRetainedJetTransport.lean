import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneRetainedAdaptedCriterion
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneRetainedChartChange
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneMonomialTransfer

/-! Transport of the prescribed powers to an affine chart on a new base. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained

open ArbitraryLogarithmic Coefficients WP.Geometry.Prestable

local notation:max "pt " R:max => Spec (CommRingCat.of R)

namespace Chart

variable {R T : Type} [CommRing R] [CommRing T] {g n : ℕ}
    {F : StableMarkedCurveFamily (pt R) g (n + 1)}
    {k : Fin (n + 1)} (c : Chart F k)

variable (t : pt T ⟶ pt R)
local notation "G" => cartesianStableFamily F t
local notation "f" => pullback.fst (PointedPrestableFamily.projection
  (StableMarkedCurveFamily.prestable F)) t
local notation "C" => actualStableLogarithmicFiniteFrames_arbitraryBase
local notation "L" => actualStableCanonicalLogarithmicLine_arbitraryBase

variable (b : Chart (cartesianStableFamily F t) k)
    (hb : b.U.val ≤ pullback.fst F.prestable.projection t ⁻¹ᵁ c.U.val)

def reframe : b.valuesˣ :=
  multiplier (X := F.prestable.curve) (Y := (G).prestable.curve)
    (M := L F) (N := L G) (Fresh.coverOf F) (C F).frame f
    (actualStableCanonicalLogarithmicLine_baseChangeIso_arbitraryBase F t)
    (C F).covers (Fresh.coverOf G) (C G).frame c.hj hb b.hj

include hb in
theorem jet_transfer (u : b.valuesˣ)
    (hu : (f).appLE _ _ hb c.t = b.t * (u : b.values)) (d : ℕ) :
    letI := c.algebra
    letI := b.algebra
    Transfers c.t b.t u (c.reframe t b hb) d (actualStablePowerPiece F d)
      (pull F t) (c.readJet d) (b.readJet d) :=
  transport_columns (X := F.prestable.curve) (Y := (G).prestable.curve)
    (M := L F) (N := L G) (Fresh.coverOf F) (C F).frame f
    (actualStableCanonicalLogarithmicLine_baseChangeIso_arbitraryBase F t)
    (Fresh.coverOf G) (C G).frame (C F).covers (C G).covers c.hj hb b.hj
    F.prestable.projection (G).prestable.projection c.t b.t u hu d

end Chart

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained
