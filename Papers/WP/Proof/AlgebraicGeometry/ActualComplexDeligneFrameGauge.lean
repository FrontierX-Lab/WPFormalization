import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneFramePatches
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetPatchLiftedChange
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetFrameQuotient

/-! The local factor taking an old logarithmic frame to the cotangent
frame at the new mark. Changes use the actual unit, oriented from the
second old frame towards the first. -/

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

structure FrameGauge where
  b : Fin S.size → Fin I → Model e → ℂ
  analytic : ∀ r z, z ∈ (K r) → ∀ i, inFrame G ((t r) ((D r).a z)) i →
    AnalyticAt ℂ (b r i) ((D r).a z)
  nonzero : ∀ r z, z ∈ (K r) → ∀ i, inFrame G ((t r) ((D r).a z)) i →
    b r i ((D r).a z) ≠ 0
  transition : ∀ r z, z ∈ (K r) → ∀ i, inFrame G ((t r) ((D r).a z)) i →
    ∀ᶠ v in 𝓝 ((D r).a z), ∀ l, inFrame G ((t r) v) l →
      b r l v = turn G i l ((t r) v) * b r i v
  metric : ∀ r l z, z ∈ (S.disk r).overlap (S.disk l) →
    ∀ i, inFrame G ((t r) ((D r).a z)) i → ∀ᶠ w in 𝓝 (x,z),
      m.normSq (D r).i ((L r) w) * Complex.normSq (b r i ((L r) w)) =
        m.normSq (D l).i ((L l) ((N r l) w)) *
          Complex.normSq (b l i ((L l) ((N r l) w)))

end System
end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
