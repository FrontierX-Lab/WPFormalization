import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDelignePassageLocalRoute
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDelignePassageCutoffAt
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneWindowBound

/-! The two uncut scalar readings at a noncentral point of an isolated disk. -/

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
    {k₀ : DetFrames P} (W : NormalWindow k₀ j)

def OffReading (x : Model d) (t : Point (base).prestable.curve) (a b : ℝ) : Prop :=
  ∃ (hx : x ∈ (P j).coordinates.domain) (hw : x ∈ W.domain)
    (_ : Smooth (P.curve j x).prestable.projection)
    (T : System F (P.curve j x))
    (hT : T.Isolates (Set.range (P.curve j x).prestable.marks))
    (B : Type) (_ : CommRing B) (p : pt B ⟶ (P.family j).base) (_ : IsOpenImmersion p)
    (s : Model d → Point (pt B))
    (hs : ∀ᶠ y in 𝓝 x, s y ≫ p = (P j).coordinates.point y)
    (_ : Smooth (cartesianStableFamily base p).prestable.projection)
    (v q : PowerPair (cartesianStableFamily base p)),
    let H := T.isolatedGauge R hx p s hs he hY hZ m hT
    FourEquations (P := P) (j := j) (s := s) hs.self_of_nhds v q (Iso.refl _) (W.solution x hw) ∧
      ∃ (r : Fin T.size) (w : ℂ), w ∈ closedBall (0 : ℂ) (T.disk r).r ∧ w ≠ 0 ∧
        t = (T.disk r).point w ≫ pullback.fst π ((P j).coordinates.point x) ∧
        a = H.value v r ((T.patch r).a w) ∧ b = H.value q r ((T.patch r).a w)

end Passage
end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
