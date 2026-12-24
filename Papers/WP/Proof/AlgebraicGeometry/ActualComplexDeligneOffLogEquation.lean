import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneLogCompare
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneIteratedPoints
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetDiskOffHeight
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDelignePointLog

/-! The two distinguished values at corresponding noncentral points are equal. -/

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

theorem off_log_equation {v : PowerPair G} {v' : PowerPair G'}
    (β : (T₀) ⟶ (H₀))
    (hβ : β = (Tail.stage base' p' (s' x') _ hs'.self_of_nhds).hom ≫ α ≫
      (Tail.stage base p (s x) _ hs.self_of_nhds).inv)
    (h₁ : (fibrePair G (s x) v).cubic.val = forward (asFamilyIso (β))
      (fibrePair G' (s' x') v').cubic.val)
    (h₂ : (fibrePair G (s x) v).quad.val = forward (asFamilyIso (β))
      (fibrePair G' (s' x') v').quad.val)
    {r : Fin S.size} {l : Fin T.size} {z w : ℂ} (hz : z ∈ (K r))
    (hw : w ∈ closedBall (0 : ℂ) (T.disk l).r) (hn : z ≠ 0) (hn' : w ≠ 0)
    (hzw : (S.disk r).point z = (T.disk l).point w ≫ α.iso.hom) :
    (J₀).value v r ((D r).a z) = (J₁).value v' l ((E l).a w) := by
  obtain ⟨hy,u,i,c,hu,hi,hc,hL⟩ := S.point_log R hx p s hs he hY hZ m hS hz hn
  obtain ⟨hy',u',i',c',hu',hi',hc',hR⟩ := T.point_log R hx' p' s' hs' he hY hZ m hT hw hn'
  let A := F.fixed (D r).i hy u
  let B := F.fixed (E l).i hy' u'
  have hpt := iterated_point R hx hs hx' hs' α (D r) (E l) hz hw hzw A B hu hu'
  rw [← hβ] at hpt
  refine (hL v).trans (Eq.trans ?_ (hR v').symm)
  refine logNumber.compare (G) (G') (s x) (s' x') A B ((Q (D r).i).frames 0)
    ((Q (E l).i).frames 0) (β) hpt.symm hi hi' hc hc'
    (m.normSq (D r).i ((D r).a z)) (m.normSq (E l).i ((E l).a w)) ?_ v v' h₁ h₂
  exact fun a _ _ h => metric_iso m hy hy' a h

end System

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
