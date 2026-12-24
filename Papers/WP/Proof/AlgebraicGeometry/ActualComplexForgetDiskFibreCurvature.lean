import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetDiskMixedHeight
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetDiskCrossDensity
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetDiskTransportWeight
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetMarkIsolatedGauge
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneWindowIsolatedGauge

/-! Transfer central potential values between two distinct systems of disks. -/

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
    (S T : System F (P.curve j x)) (R : P.Pairs) (hx : x ∈ (P j).coordinates.domain)
    {B : Type} [CommRing B] (p : pt B ⟶ (P.family j).base)
    (s : Model d → Point (pt B))
    (hs : ∀ᶠ y in 𝓝 x, s y ≫ p = (P j).coordinates.point y)
    (he : e = d + 1) (hY : chartAtlas Y) (hZ : chartAtlas Z)
    [Smooth (P.curve j x).prestable.projection]
    [∀ a, SmoothOfRelativeDimension d (Y a).ground]
    [∀ a, LocallyOfFiniteType (Z a).ground]
    {V : Q.Pairs} (m : Hermitian.Metric (line V 0))


open Moving Moving.FibreIntegral Moving.FibreIntegral.Relative
open Relative.Density
local notation "U" => System.familyCover S R hx he hY hZ
local notation "W" => System.familyCover T R hx he hY hZ
local notation "D" i => System.disk S i
local notation "E" i => System.disk T i
local notation "δ" i:max j:max => Disk.change (Disk.small (D i)) (Disk.small (E j))


theorem central_reading {a : Relative.Curvature (U)} (h : S.Framed R hx he hY hZ m a)
    (i : Fin S.size) (z : ℂ) (hz : z ∈ ball (0 : ℂ) (D i).r) :
    a.vertical x i z = readMetric m (S.patch i).i (S.patch i).a z 1 Complex.I := by
  let L := (S.patch i).sheet R hx he hY hZ
  let G (w : ℂ) := (x,w)
  let A := ContinuousLinearMap.inr ℝ (Model d) ℂ
  have hg : HasFDerivAt G A z := by
    simpa [G,A,ContinuousLinearMap.inr] using
      (hasFDerivAt_const (𝕜 := ℝ) x z).prodMk (hasFDerivAt_id (𝕜 := ℝ) z)
  have hd := ball_subset_closedBall hz
  have heq : L ∘ G =ᶠ[𝓝 z] (S.patch i).a := by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    exact (S.patch i).sheet_at R hx he hY hZ (ball_subset_closedBall hw)
  have hl : AnalyticAt ℂ L (G z) := ((S.patch i).sheet_near R hx he hY hZ hd).1
  have hc := (hl.differentiableAt.restrictScalars ℝ).hasFDerivAt.comp z hg
  have hh := (hc.congr_of_eventuallyEq heq.symm).fderiv
  rw [Curvature.vertical,restrict,h.reading _ _ _ _ _ _ _ _ _ hd,readMetric,readMetric,
    (S.patch i).sheet_at R hx he hY hZ hd,hh]
  rfl

end System
end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
