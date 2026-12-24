import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDelignePassageBoundBranch

/-! A uniform bound for all readings at one orbit of the total space. -/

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

namespace Fibre

open Tail SepTree.Cutting

open Metric

variable {hr : 2 < 2 * g + n} {P : Pieces Y d} {Q : Pieces Z e}
    {F : Projection (stableSystem hr) Q P} {C : StableMarkedCurveFamily k g n}

namespace Passage

variable (F : Projection (stableSystem hr) Q P) (R : P.Pairs)
    (i : Index Z) (j : Index Y) {x : Model d}

open Deligne Deligne.Symbol Deligne.Split.Vanishing Moving
open Fibre.System System.FrameGauge

local notation:max "pt " K₀:max => Spec (CommRingCat.of K₀)
local notation "base" => StableMarkedFamilyOver.family (P.family j)
local notation "π" => PointedPrestableFamily.projection (StableMarkedCurveFamily.prestable base)
local notation "C₀" => Pieces.curve P j x

variable (he : e = d + 1) (hY : chartAtlas Y) (hZ : chartAtlas Z)
    [∀ a, SmoothOfRelativeDimension d (Y a).ground]
    [∀ a, LocallyOfFiniteType (Z a).ground]
    {V : Q.Pairs} (m : Hermitian.Metric (line V 0))
    {k₀ : DetFrames P} {W : NormalWindow k₀ j}

def OrbitBound (W : NormalWindow k₀ j) (both : Prop) (c : ℝ)
    (u : Q.Orbits) (x : Model d) : Prop :=
  ∀ (i : Index Z) (y : Model e) (hy : y ∈ (Q i).coordinates.domain),
    Q.orbit ⟨i, y, hy⟩ = u →
    ∀ (a : P.curve (F.onIndex i) (F.onChart i y) ⟶ P.curve j x),
      BoundedAt F R j he hY hZ m W both c x
        ((F.fixed i hy a).point ≫ pullback.fst π ((P j).coordinates.point x))

end Passage
end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
