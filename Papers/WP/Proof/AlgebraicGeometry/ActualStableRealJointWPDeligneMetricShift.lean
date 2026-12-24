import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPDeligneWindowShift

/-! Deligne metric variation is independent of the frames used for the normalized coefficient. -/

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
    {V : Q.Pairs} (m m' : Hermitian.Metric (line V 0))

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
local notation "U" => familyCover S R hx he hY hZ
local notation "At" r => Patch.i (D r)

variable {k₀ : DetFrames P} {W W' : NormalWindows k₀}

theorem metric_shift (hW : Evaluation.GeometricWindows W) (hW' : Evaluation.GeometricWindows W')
    (hS : S.Isolates (Set.range (C₀).prestable.marks))
    {A A' : Relative.Curvature (U)} (ha : S.Framed R hx he hY hZ m A)
    (ha' : S.Framed R hx he hY hZ m' A') :
    Real.log (smoothNorm R hx he hY hZ m' F hW') =
      Real.log (smoothNorm R hx he hY hZ m F hW) +
        S.shiftEnergy R hx he hY hZ m m' A A' := by
  obtain ⟨Λ₁, hL⟩ := adapted_windows k₀ hr
  obtain ⟨B, hB, M, hM, hp⟩ := hL j x hx
  let _ := hp inferInstance
  have hw := Λ₁.contains j x hx
  have hg := hM.geometric x hw
  have hn : Complex.normSq ((Λ₁.patch j x hx).coeff x) ≠ 0 :=
    (Complex.normSq_pos.mpr ((Λ₁.patch j x hx).window.nonzero hw)).ne'
  rw [smoothNorm_eq R hx he hY hZ m' F hW' hg, smoothNorm_eq R hx he hY hZ m F hW hg,
    Real.log_div (Real.exp_pos _).ne' hn, Real.log_div (Real.exp_pos _).ne' hn,
    Real.log_exp, Real.log_exp, S.window_shift R hx he hY hZ m m' hM hw hS ha ha',
    add_sub_right_comm]

end System
end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
