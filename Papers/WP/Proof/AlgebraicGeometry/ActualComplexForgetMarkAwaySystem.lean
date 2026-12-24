import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetMarkContinuity
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneFrameGauge

/-! Extend local formulas specified away from the original sections by canonical limits. -/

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

def agreesAway (f : Fin S.size → Fin I → Model e → ℂ) : Prop :=
  ∀ r z, z ∈ (K r) → ∀ i, inFrame G ((t r) ((D r).a z)) i →
    ∃ u, AnalyticAt ℂ u ((D r).a z) ∧ u ((D r).a z) ≠ 0 ∧
      (D r).quotientAt R hx p s hs i z u ∧
      ∀ᶠ v in 𝓝 ((D r).a z), v ∈ (𝒟 r) → u v = f r i v

def turnsAway (f : Fin S.size → Fin I → Model e → ℂ) : Prop :=
  ∀ r z, z ∈ (K r) → ∀ i, inFrame G ((t r) ((D r).a z)) i →
    ∀ᶠ v in 𝓝 ((D r).a z), v ∈ (𝒟 r) → ∀ l, inFrame G ((t r) v) l →
      f r l v = turn G i l ((t r) v) * f r i v

def metricAway (f : Fin S.size → Fin I → Model e → ℂ) : Prop :=
  ∀ r l z, z ∈ (S.disk r).overlap (S.disk l) →
    ∀ i, inFrame G ((t r) ((D r).a z)) i → ∀ᶠ w in 𝓝 (x, z), (L r) w ∈ (𝒟 r) →
      m.normSq (D r).i ((L r) w) * Complex.normSq (f r i ((L r) w)) =
        m.normSq (D l).i ((L l) ((N r l) w)) *
          Complex.normSq (f l i ((L l) ((N r l) w)))

variable (f : Fin S.size → Fin (actualStableLogarithmicFiniteFrames_arbitraryBase
    (cartesianStableFamily (P.family j).family p)).size → Model e → ℂ)

omit [Smooth (P.curve j x).prestable.projection]
    [∀ a, SmoothOfRelativeDimension d (Y a).ground]
    [∀ a, LocallyOfFiniteType (Z a).ground] in
theorem extend_facts (h : S.agreesAway R hx p s hs f)
    (r : Fin S.size) (z : ℂ) (hz : z ∈ (K r)) (i : Fin I)
    (hi : inFrame G ((t r) ((D r).a z)) i) :
    AnalyticAt ℂ ((A₀ r) (f r i)) ((D r).a z) ∧
    (A₀ r) (f r i) ((D r).a z) ≠ 0 ∧
    (∀ᶠ v in 𝓝 ((D r).a z), (𝓝[𝒟 r] v).NeBot) ∧
    ∀ᶠ v in 𝓝 ((D r).a z), v ∈ (𝒟 r) → (A₀ r) (f r i) v = f r i v := by
  obtain ⟨u,ha,hn,hm,he⟩ := h r z hz i hi
  have hd := (D r).quotient_dense R hx p s hs hz hm
  have hu := (D r).extend_away R hx p s hs hd ha he
  refine ⟨ha.congr hu.symm,hu.eq_of_nhds.symm ▸ hn,hd,?_⟩
  filter_upwards [hu,he] with v hv hv'
  exact fun h' => hv.trans (hv' h')

end System
end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
