import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetMarkGauge
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetMarkChosen
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetMarkCover

/-! Construct the noncollision values on every isolated patch and check their frame changes. -/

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

local notation "𝒟" r => Patch.awaySet (D r) R hx p s hs
local notation "A₀" r => Patch.extendAway (D r) R hx p s hs

variable [IsOpenImmersion p]
    [Smooth (cartesianStableFamily (P.family j).family p).prestable.projection]


local notation "C₀" => Pieces.curve P j x
local notation "Λ" => fun r => Patch.logarithmic (D r) R hx p s hs


omit [∀ a, SmoothOfRelativeDimension d (Y a).ground]
    [∀ a, LocallyOfFiniteType (Z a).ground] in
include he hY hZ in
theorem logarithmic_facts
    (hS : S.Isolates (Set.range (C₀).prestable.marks)) :
    S.agreesAway R hx p s hs (Λ) ∧ S.turnsAway R hx p s hs (Λ) ∧
      ∀ r z, z ∈ (K r) → ∀ i, inFrame G ((t r) ((D r).a z)) i →
        ∀ᶠ y in 𝓝 ((D r).a z), y ∈ (𝒟 r) →
          (D r).LogValue R hx p s hs y i ((Λ) r i y) := by
  have get (r : Fin S.size) (z : ℂ) (hz : z ∈ (K r))
      (i : Fin I) (hi : inFrame G ((t r) ((D r).a z)) i) :=
    (D r).charted_exists R hx p s hs he hY hZ hz
      (fun l hl => hS r z hz ⟨l,hl.symm⟩) i hi
  refine ⟨?_,?_,?_⟩
  · intro r z hz i hi
    obtain ⟨u,ha,hn,hu⟩ := get r z hz i hi
    refine ⟨u,ha,hn,hu.quotient _ _ _ _ _ _,?_⟩
    filter_upwards [hu.facts _ _ _ _ _ _ hz hi] with y hy ho
    exact (hy ho).2.1
  · intro r z hz i hi
    obtain ⟨u,_,_,hu⟩ := get r z hz i hi
    filter_upwards [hu.facts _ _ _ _ _ _ hz hi] with y hy ho
    exact (hy ho).2.2
  intro r z hz i hi
  obtain ⟨u,_,_,hu⟩ := get r z hz i hi
  filter_upwards [hu.facts _ _ _ _ _ _ hz hi] with y hy ho
  exact (hy ho).1

end System
end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
