import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneFlatDisk

/-! The entire height density vanishes on the retained flat part of a disk. -/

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

local notation "W" => Relative.Cover.weight (U) i i

theorem flat_density {A₀ : Relative.Curvature (U)} (v : PowerPair G)
    (ha : S.Framed R hx he hY hZ m A₀)
    (hc : UnitNear (H.coefficient v.cubic i) x (S.disk i).small.r)
    (hd : UnitNear (H.coefficient v.quad i) x (S.disk i).small.r) :
    ∃ b, ∀ (g f : Relative.Field (U)) (ψ : ℝ → ℝ), H.Follows v g ψ → Retains ψ b →
      ∀ z ∈ tsupport (restrict x (W)), F.FibreFlat m (D i).i ((D i).a z) →
        ((Display.full g A₀ f).slice x).value i z = 0 := by
  obtain ⟨u,hu,hv,heq⟩ := Framed.vertical S R hx he hY hZ m ha
  obtain ⟨b,hb⟩ := unit_near (hu i).continuous hc hd
  refine ⟨b,?_⟩
  intro g f ψ hg hψ z hz hflat
  have hw := (active_support (S := S) (R := R) (hx := hx)
    (he := he) (hY := hY) (hZ := hZ)).self_of_nhds i
  have hl := ball_subset_ball (S.disk i).small_lt.le (hw hz)
  have ht := flat_vertical S R hx he hY hZ m hl hflat (heq i z (ball_subset_closedBall hl))
  have hclip := (H.frame_clip v heq hg).self_of_nhds i
  obtain ⟨a,h₁,h₂,h₃⟩ := hb.self_of_nhds _ _ ψ hψ hw hclip z hz
  have hm : ContDiff ℝ ∞ (restrict x (u i)) :=
    (hu i).comp (contDiff_const.prodMk contDiff_id)
  let L₀ := (Display.full g A₀ f).slice x
  have hΩ : L₀.omega i z = Plane.dd (restrict x (u i)) z := congrFun (hv x i) z
  have h₀ : LogFrame (L₀.first i) z := ht.with_unit h₁ h₂ h₃
  obtain ⟨ho,hh⟩ := (ht.flat hm hΩ h₀).zero (L₀.smooth i)
  change L₀.value i z = 0
  rw [Slice.value,Slice.residual,ho,hh,sub_zero,mul_zero,mul_zero,add_zero]

end FrameGauge

end System
end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
