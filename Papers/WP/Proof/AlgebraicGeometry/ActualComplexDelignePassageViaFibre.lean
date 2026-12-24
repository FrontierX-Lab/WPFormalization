import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneRegularToOld
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDelignePassageMatch
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDelignePassageAt
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneOffLogEquation
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneSpecializedPair

/-! The regular scalar is the original gauge value when the two powers specialize equally. -/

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

open Fibre.System Deligne ArbitraryLogarithmic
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

set_option maxHeartbeats 380000 in
-- Compare the two section rings through the induced map on the iterated fibres.
theorem field_via_fibre {y : Model e} (ha : AtPoint F i j p q m t u y)
    (hq : q y ≫ σ = s x)
    {l : Fin T.size} {w : ℂ}
    (hw : w ∈ closedBall (0 : ℂ) (T.disk l).r) (hn : w ≠ 0)
    (hp : q y ≫ ρ = ((T.disk l).point w ≫ α.iso.hom) ≫
      pullback.fst pr ((P j).coordinates.point x))
    {v : PowerPair G} {v' : PowerPair G'}
    [Smooth (H₀).prestable.projection] [Smooth (H₁).prestable.projection]
    (β : (H₁) ⟶ (H₀))
    (hβ : β = (Tail.stage base' p' (s' x') _ hs'.self_of_nhds).hom ≫ α ≫ (E₀).inv)
    (h₁ : (fibrePair G (s x) v).cubic.val = forward (asFamilyIso β)
      (fibrePair G' (s' x') v').cubic.val)
    (h₂ : (fibrePair G (s x) v).quad.val = forward (asFamilyIso β)
      (fibrePair G' (s' x') v').quad.val) :
    field (P := P) i j p q m t u v y = (J₁).value v' l ((D₁ l).a w) := by
  obtain ⟨hy, b, hc, hi, hb, hL⟩ := ha (s x) hq inferInstance
  obtain ⟨hy', b', t', c', hc', hi', hb', hR⟩ := T.point_log R hx' p' s' hs'
    he hY hZ m hT hw hn
  let A' := F.fixed i hy b
  let W := F.fixed (D₁ l).i hy' b'
  have hpt := match_point F R j p s hs hx' p' s' hs' α (q y) (D₁ l) hw hp A' W hc hc'
  rw [← hβ] at hpt
  refine (hL v).trans (Eq.trans ?_ (hR v').symm)
  refine logFibre.compare_old G G' (s x) (s' x') A' W ((Q i).frames 0)
    ((Q (D₁ l).i).frames 0) (i := t) (j := t') (v := u y) (w := c')
    β hpt.symm hi hi' hb hb'
    (m.normSq i y) (m.normSq (D₁ l).i ((D₁ l).a w)) ?_ v v' h₁ h₂
  exact fun a _ _ h => metric_iso m hy hy' a h

end Passage
end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
