import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneIteratedPoints
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneTransportPowers
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDelignePassageFields

/-! Transport the lifted point across arbitrary presentations of the old fibre. -/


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
    (i : Index Z) (j : Index Y)

local notation "J" => F.onIndex i
local notation "A" => R J j

local notation:max "pt " B:max => Spec (CommRingCat.of B)
variable {B : Type} [CommRing B] (p : pt B ⟶ (P.family j).base)
local notation "pr" => PointedPrestableFamily.projection
  (StableMarkedCurveFamily.prestable (StableMarkedFamilyOver.family (P.family j)))
local notation "G" => cartesianStableFamily (StableMarkedFamilyOver.family (P.family j)) p

open Deligne.MarkTest

local notation "L" => MarkedChartSpan.right (ComparisonChart.span (Landing.chart (F i)))
local notation "M" => MarkedChartSpan.left (Pair.span A)
local notation "B₁" => pullback.fst L M
local notation "V₁" => pullback.snd L M

open Vertical Position
local notation "E₁" => ComparisonChart.span (Landing.chart (F i))
local notation "E₂" => Pair.span A
local notation "σ" => pullback.snd pr p
local notation "ρ" => pullback.fst pr p


open Fibre.System Deligne
local notation "base" => StableMarkedFamilyOver.family (P.family j)
variable {x : Model d} (s : Model d → Point (pt B))
    (hs : s x ≫ p = (P j).coordinates.point x)
    {j' : Index Y} {x' : Model d} (hx' : x' ∈ (P j').coordinates.domain)
    {B' : Type} [CommRing B'] (p' : pt B' ⟶ (P.family j').base)
    (s' : Model d → Point (pt B'))
    (hs' : ∀ᶠ y in 𝓝 x', s' y ≫ p' = (P j').coordinates.point y)
    (α : P.curve j' x' ⟶ P.curve j x)

local notation "base'" => StableMarkedFamilyOver.family (P.family j')
local notation "G'" => cartesianStableFamily base' p'
local notation "H₀" => cartesianStableFamily G (s x)
local notation "H₁" => cartesianStableFamily G' (s' x')
local notation "E₀" => Tail.stage base p (s x) _ hs

theorem match_point
    (q : Point (pullback pr p)) (D : Patch F (P.curve j' x'))
    {w : ℂ} (hw : w ∈ closedBall (0 : ℂ) D.disk.r)
    (he : q ≫ ρ = (D.disk.point w ≫ α.iso.hom) ≫
      pullback.fst pr ((P j).coordinates.point x))
    (u : Lift hr (H₀)) (u' : Lift hr (H₁))
    (hu : u.point ≫ pullback.fst (G).prestable.projection (s x) = q)
    (hu' : u'.point ≫ pullback.fst (G').prestable.projection (s' x') =
        D.lifted R hx' p' s' hs' (D.a w)) :
    u'.point ≫
      ((Tail.stage base' p' (s' x') _ hs'.self_of_nhds).hom ≫ α ≫ (E₀).inv).iso.hom = u.point := by
  apply stage_point (E₀) (Tail.stage base' p' (s' x') _ hs'.self_of_nhds) α
  rw [← Category.assoc, lift_disk R hx' hs' D hw u' hu']
  symm
  apply pullback.hom_ext
  · rw [Category.assoc, Tail.stage_fst, ← Category.assoc, hu, he]
  change (u.point ≫ (E₀).hom.iso.hom) ≫ (P.curve j x).prestable.projection =
    (D.disk.point w ≫ α.iso.hom) ≫ (P.curve j x).prestable.projection
  rw [Category.assoc, (E₀).hom.hom_over, u.section_eq, Category.assoc, α.hom_over,
    D.disk.ground_eq hw]

end Passage
end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
