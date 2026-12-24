import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneIteratedHeight
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneTransportPowers

/-! Equality of isolated displays is a consequence of the two specialized equations. -/

noncomputable section
set_option autoImplicit false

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


namespace System

open Deligne.Split.Vanishing ArbitraryLogarithmic
local notation:max "pt " K:max => Spec (CommRingCat.of K)

variable {j : Index Y} {x : Model d}
    (S : System F (P.curve j x)) (R : P.Pairs) (hx : x ∈ (P j).coordinates.domain)
    {B : Type} [CommRing B] (p : pt B ⟶ (P.family j).base)
    (s : Model d → Point (pt B))
    (hs : ∀ᶠ y in 𝓝 x, s y ≫ p = (P j).coordinates.point y)
    (he : e = d + 1) (hY : chartAtlas Y) (hZ : chartAtlas Z)
    [Smooth (P.curve j x).prestable.projection]
    [∀ a, SmoothOfRelativeDimension d (Y a).ground]
    [∀ a, LocallyOfFiniteType (Z a).ground]
    {V : Q.Pairs} (m : Hermitian.Metric (line V 0))

local notation "base" => StableMarkedFamilyOver.family (P.family j)
local notation "G" => cartesianStableFamily base p
local notation "I" => ActualStableLogarithmicFiniteFramesArbitraryBase.size
  (actualStableLogarithmicFiniteFrames_arbitraryBase G)
local notation "D" r => System.patch S r
local notation "K" r => closedBall (0 : ℂ) (Disk.r (S.disk r))
local notation "t" r => Patch.lifted (D r) R hx p s hs
local notation "L" r => Patch.sheet (D r) R hx he hY hZ
local notation "N" r:max l:max => Patch.cross (D r) (D l) R hx he hY hZ


open Deligne Deligne.Symbol Moving Moving.FibreIntegral Moving.FibreIntegral.Relative
open Relative.Density Plane FrameGauge

local notation "C₀" => Pieces.curve P j x
local notation "U" T => familyCover T R hx he hY hZ

local notation "𝒟" r => Patch.awaySet (D r) R hx p s hs
local notation "A₀" r => Patch.extendAway (D r) R hx p s hs
local notation "Λ" => fun r => Patch.logarithmic (D r) R hx p s hs
local notation "pr" => PointedPrestableFamily.projection
  (StableMarkedCurveFamily.prestable (StableMarkedFamilyOver.family (P.family j)))
local notation "H₀" => cartesianStableFamily G (s x)

variable [IsOpenImmersion p]
    [Smooth (cartesianStableFamily (P.family j).family p).prestable.projection]
    (hS : S.Isolates (Set.range (P.curve j x).prestable.marks))

local notation "J₀" => System.isolatedGauge S R hx p s hs he hY hZ m hS
open Vertical

variable {j' : Index Y} {x' : Model d} (T : System F (P.curve j' x'))
    (hx' : x' ∈ (P j').coordinates.domain)
    {B' : Type} [CommRing B'] (p' : pt B' ⟶ (P.family j').base)
    (s' : Model d → Point (pt B'))
    (hs' : ∀ᶠ y in 𝓝 x', s' y ≫ p' = (P j').coordinates.point y)
    [IsOpenImmersion p']
    [Smooth (cartesianStableFamily (P.family j').family p').prestable.projection]
    [Smooth (P.curve j' x').prestable.projection]
    (hT : T.Isolates (Set.range (P.curve j' x').prestable.marks))
    (α : P.curve j' x' ⟶ P.curve j x)

local notation "base'" => StableMarkedFamilyOver.family (P.family j')
local notation "G'" => cartesianStableFamily base' p'
local notation "T₀" => cartesianStableFamily G' (s' x')
local notation "J₁" => System.isolatedGauge T R hx' p' s' hs' he hY hZ m hT
local notation "E" l => System.patch T l
local notation "E₀" => Tail.stage base p (s x) _ (Filter.Eventually.self_of_nhds hs)
local notation "E₁" => Tail.stage base' p' (s' x') _ (Filter.Eventually.self_of_nhds hs')
local notation "V₀" => familyCover T R hx' he hY hZ


variable {S T R hx hx' p s hs p' s' hs' he hY hZ m}

omit [Smooth (P.curve j x).prestable.projection]
    [Smooth (P.curve j' x').prestable.projection]
    [∀ a, SmoothOfRelativeDimension d (Y a).ground]
    [∀ a, LocallyOfFiniteType (Z a).ground]
    [IsOpenImmersion p] [IsOpenImmersion p']
    [Smooth (cartesianStableFamily (P.family j).family p).prestable.projection]
    [Smooth (cartesianStableFamily (P.family j').family p').prestable.projection] in
theorem specialized_powers {v : PowerPair G} {v' : PowerPair G'}
    (β : (T₀) ⟶ (H₀))
    (hβ : β = (Tail.stage base' p' (s' x') _ hs'.self_of_nhds).hom ≫ α ≫
      (Tail.stage base p (s x) _ hs.self_of_nhds).inv)
    (hv : SpecializedPair hs.self_of_nhds hs'.self_of_nhds α v v') :
    (fibrePair G (s x) v).cubic.val = forward (asFamilyIso β)
      (fibrePair G' (s' x') v').cubic.val ∧
    (fibrePair G (s x) v).quad.val = forward (asFamilyIso β)
      (fibrePair G' (s' x') v').quad.val := by
  simp only [SpecializedPair, Pieces.curve] at hv
  exact transport_powers base p (s x) hs.self_of_nhds v base' p' (s' x')
    hs'.self_of_nhds v' α β hβ hv.1 hv.2

theorem specialized_height
    (hS : S.Isolates (Set.range (P.curve j x).prestable.marks))
    (hT : T.Isolates (Set.range (P.curve j' x').prestable.marks))
    {v q : PowerPair G} {v' q' : PowerPair G'}
    (hv : SpecializedPair hs.self_of_nhds hs'.self_of_nhds α v v')
    (hq : SpecializedPair hs.self_of_nhds hs'.self_of_nhds α q q')
    {g f : Relative.Field (U S)} {g' f' : Relative.Field (V₀)} {η φ : ℝ → ℝ}
    {a : Relative.Curvature (U S)} {a' : Relative.Curvature (V₀)}
    (ha : S.Framed R hx he hY hZ m a) (ha' : T.Framed R hx' he hY hZ m a')
    (hg : (S.isolatedGauge R hx p s hs he hY hZ m hS).Follows v g η)
    (hg' : (T.isolatedGauge R hx' p' s' hs' he hY hZ m hT).Follows v' g' η)
    (hf : (S.isolatedGauge R hx p s hs he hY hZ m hS).Follows q f φ)
    (hf' : (T.isolatedGauge R hx' p' s' hs' he hY hZ m hT).Follows q' f' φ) :
    (Display.full g a f).potential x = (Display.full g' a' f').potential x' := by
  let e₀ := Tail.stage base p (s x) _ hs.self_of_nhds
  let e₁ := Tail.stage base' p' (s' x') _ hs'.self_of_nhds
  let a₀ := e₁.hom ≫ α ≫ e₀.inv
  have h₁ := specialized_powers (hs := hs) (hs' := hs') α a₀ rfl hv
  have h₂ := specialized_powers (hs := hs) (hs' := hs') α a₀ rfl hq
  exact iterated_height (hs := hs) (hs' := hs') hS hT α hS hT
    (v := v) (v' := v') (q := q) (q' := q') a₀ rfl
    h₁ h₂ ha ha' hg hg' hf hf'

end System

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
