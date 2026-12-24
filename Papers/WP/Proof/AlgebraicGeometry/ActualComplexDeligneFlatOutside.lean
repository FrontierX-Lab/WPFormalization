import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneFlatDensity

/-! A single cutoff suffices away from disks containing the divisor. -/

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
open Plane Relative.Density Division

local notation "U" => familyCover S R hx he hY hZ

namespace FrameGauge

variable {S R hx p s hs he hY hZ m}
    (H : FrameGauge S R hx p s hs he hY hZ m)
    {i : Fin S.size}

local notation "W" r => Relative.Cover.weight (U) r r

theorem flat_outside {A₀ : Relative.Curvature (U)} (v : PowerPair G)
    (ha : S.Framed R hx he hY hZ m A₀)
    {a b : ℕ} {C : Cut (P.curve j x) 3 a} {E : Cut (P.curve j x) 2 b}
    (hc : H.Rooted C v.cubic) (hd : H.Rooted E v.quad) :
    ∃ B₀, ∀ (g f : Relative.Field (U)) (ψ : ℝ → ℝ), H.Follows v g ψ → Retains ψ B₀ →
      ∀ r, (S.disk r).point 0 ∉ Evaluation.support C ∪ Evaluation.support E →
      ∀ z ∈ tsupport (restrict x (W r)), F.FibreFlat m (D r).i ((D r).a z) →
        ((Display.full g A₀ f).slice x).value r z = 0 := by
  classical
  obtain ⟨l,⟨hl⟩⟩ := hc
  obtain ⟨l₂,⟨hk⟩⟩ := hd
  let I' := {r : Fin S.size // (S.disk r).point 0 ∉ Evaluation.support C ∪ Evaluation.support E}
  have hr (r : I') := H.flat_density v ha
    (hl.outside r.1 (fun h => r.2 (Or.inl ((l.range _).mpr h))))
    (hk.outside r.1 (fun h => r.2 (Or.inr ((l₂.range _).mpr h))))
  choose t₀ ht using hr
  obtain ⟨B₀,hB⟩ := (Set.finite_range t₀).bddAbove
  refine ⟨B₀,?_⟩
  intro g f ψ hg hψ r h
  exact ht ⟨r,h⟩ g f ψ hg (hψ.mono (hB (Set.mem_range_self _)))

end FrameGauge

end System
end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
