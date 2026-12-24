import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDelignePassagePoint
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetPatchObserved

/-! Identification with every disk mapping to the same point on a smooth fibre. -/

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

local notation "J" => F.onIndex i
local notation "A" => R J j

local notation "L" => MarkedChartSpan.right (ComparisonChart.span (Landing.chart (F i)))
local notation "M" => MarkedChartSpan.left (Pair.span A)
local notation "B" => pullback.fst L M
local notation "V" => pullback.snd L M

local notation "N" => MarkedChartSpan.right (Pair.span A)
local notation "G" => StableMarkedFamilyOver.family (P.family j)

local notation "o" => IsLocalRing.closedPoint ℂ

local notation "π" => PointedPrestableFamily.projection (StableMarkedCurveFamily.prestable G)

theorem route_identified (hx : x ∈ (P j).coordinates.domain)
    (he : e = d + 1) (hY : chartAtlas Y) (hZ : chartAtlas Z)
    {y : Model e} (hy : y ∈ (Q i).coordinates.domain)
    {w : Point (pullback L M)} (hc : w ≫ V ≫ N = (P j).coordinates.point x)
    (hB : w ≫ B = (F i).point y)
    [hsm : Smooth (P.curve j x).prestable.projection]
    (D : Patch F (P.curve j x)) {u : ℂ} (hu : u ∈ closedBall (0 : ℂ) D.disk.r)
    (hp : w ≫ place F R i j = D.disk.point u ≫ pullback.fst π ((P j).coordinates.point x)) :
    Nonempty (Q.curve i y ⟶ Q.curve D.i (D.a u)) := by
  obtain ⟨a,ha⟩ := evaluate F R i j hy hB hc
  have ho := (D.observes_near R hx he hY hZ hu).self_of_nhds
  rw [D.sheet_at R hx he hY hZ hu, D.family_at R hx he hY hZ hu] at ho
  exact Patch.identified hsm ⟨hy,a,ha.trans hp⟩ ho

end Passage
end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
