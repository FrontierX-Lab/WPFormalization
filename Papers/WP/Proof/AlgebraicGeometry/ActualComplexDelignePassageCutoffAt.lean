import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDelignePassageCutoff
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDelignePassageAwayDisk
/-! After the fixed cutoff, the local field is the prescribed field on the comparison disk. -/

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

open Deligne.Adjunction Deligne.Split.Vanishing
local notation "𝒜" => actualStableLogarithmicFiniteFrames_arbitraryBase G
local notation "𝒳" => PointedPrestableFamily.curve (StableMarkedCurveFamily.prestable G)
local notation "𝒪" => charts G
local notation "K₁" => actualStableCanonicalModuleLine_arbitraryBase G

variable {z : Model e} (γ : Model e → Point
      (pullback (F i).chart.span.right (R (F.onIndex i) j).span.left))
    (q : Model e → Point (pullback (P.family j).family.prestable.projection p))

open System.FrameGauge Deligne
variable [∀ a, LocallyOfFiniteType (Z a).ground]
    {V : Q.Pairs} (m : Hermitian.Metric (line V 0))
    (t : Fin (actualStableLogarithmicFiniteFrames_arbitraryBase
      (cartesianStableFamily (P.family j).family p)).size)
    (u : Model e → ℂ)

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

variable (he : e = d + 1) (hY : chartAtlas Y) (hZ : chartAtlas Z)
    [∀ a, SmoothOfRelativeDimension d (Y a).ground]
    [IsOpenImmersion p']
    [Smooth (cartesianStableFamily (P.family j').family p').prestable.projection]
    [Smooth (P.curve j' x').prestable.projection]
    (T : System F (P.curve j' x'))
    (hT : T.Isolates (Set.range (P.curve j' x').prestable.marks))

local notation "J₁" => System.isolatedGauge T R hx' p' s' hs' he hY hZ m hT
local notation "D₁" l => System.patch T l

open Moving Moving.FibreIntegral

theorem field_at {y : Model e}
    (ha : Away (P := P) j p (q y) → AtPoint F i j p q m t u y)
    (hq : q y ≫ σ = s x)
    {l : Fin T.size} {w : ℂ}
    (hw : w ∈ closedBall (0 : ℂ) (T.disk l).r) (hn : w ≠ 0)
    (hp : q y ≫ ρ = ((T.disk l).point w ≫ α.iso.hom) ≫
      pullback.fst pr ((P j).coordinates.point x))
    {v : PowerPair G} {v' : PowerPair G'}
    (hv : SpecializedPair (P := P) (j := j) (j' := j') (s := s) (s' := s')
      (x := x) (x' := x') hs hs'.self_of_nhds α v v') :
    field (P := P) i j p q m t u v y = (J₁).value v' l ((D₁ l).a w) := by
  have h := away_disk F j p s hs α T hT hq hw hn hp
  exact field_compare F R i j p q m t u s hs hx' p' s' hs' α he hY hZ T hT
    (ha h) hq hw hn hp hv

theorem cutoff_at {y : Model e}
    (ha : Away (P := P) j p (q y) → AtPoint F i j p q m t u y)
    (hq : q y ≫ σ = s x)
    {l : Fin T.size} {w : ℂ}
    (hw : w ∈ closedBall (0 : ℂ) (T.disk l).r) (hn : w ≠ 0)
    (hp : q y ≫ ρ = ((T.disk l).point w ≫ α.iso.hom) ≫
      pullback.fst pr ((P j).coordinates.point x))
    {v : PowerPair G} {v' : PowerPair G'}
    (hv : SpecializedPair (P := P) (j := j) (j' := j') (s := s) (s' := s')
      (x := x) (x' := x') hs hs'.self_of_nhds α v v')
    {φ : ℝ → ℝ} {g' : Relative.Field (familyCover T R hx' he hY hZ)}
    (hg : (J₁).Follows v' g' φ) :
    (φ ∘ field (P := P) i j p q m t u v) y = g'.val l (x', w) := by
  have h := away_disk F j p s hs α T hT hq hw hn hp
  exact cutoff_compare F R i j p q m t u s hs hx' p' s' hs' α he hY hZ T hT
    (ha h) hq hw hn hp hv hg

end Passage
end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
