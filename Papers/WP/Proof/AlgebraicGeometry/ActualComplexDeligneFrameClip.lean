import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneUniformTracks
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneWindowTracks

/-! On every nearby weight support, clipping commutes with the actual chart expression. -/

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

namespace FrameGauge

variable {S R hx p s hs he hY hZ m}
    (H : FrameGauge S R hx p s hs he hY hZ m)
    {z : ℂ}

local notation "u" => Deligne.Split.Vanishing.reading


variable [IsOpenImmersion p]
open Deligne Deligne.Symbol Moving Moving.FibreIntegral Moving.FibreIntegral.Relative

local notation "U" => familyCover S R hx he hY hZ


open Plane

local notation "C₀" => Pieces.curve P j x
local notation "W₀" i => Relative.Cover.weight (U) i i
local notation "K₀" i => closedBall (0 : ℂ) (Disk.r (Disk.small (S.disk i)))

variable {g₁ : Fin S.size → Model d × ℂ → ℝ}


omit [IsOpenImmersion p] in
theorem frame_clip (v : PowerPair G) {f : Relative.Field (U)} {φ : ℝ → ℝ}
    (hg : ∀ i z, z ∈ (K i) →
      g₁ i =ᶠ[𝓝 (x, z)] logMetric m (D i).i ∘ (L i))
    (hf : ∀ i z, z ∈ (K i) →
      f.val i =ᶠ[𝓝 (x, z)] (φ ∘ H.value v i) ∘ (L i)) :
    ∀ᶠ y in 𝓝 x, ∀ i, Clipped (restrict y (W₀ i)) (restrict y (f.val i)) φ
      (raw (g₁ i) (H.coefficient v.cubic i) (H.coefficient v.quad i)) y := by
  have hs := S.support_germ R hx he hY hZ
    (P₀ := fun i p => f.val i p = φ (H.value v i ((L i) p)) ∧
      g₁ i p = logMetric m (D i).i ((L i) p)) (fun i z hz => by
        have hl := ball_subset_closedBall (ball_subset_ball (S.disk i).small_lt.le hz)
        exact (hf i z hl).and (hg i z hl))
  filter_upwards [hs] with y hy i z hz
  have hn := ((continuous_const.prodMk continuous_id).tendsto z).eventually (hy i z hz)
  filter_upwards [hn] with l hl
  simp only [id_eq] at hl
  unfold restrict
  rw [hl.1,Plane.raw,hl.2]
  rfl

end FrameGauge
end System
end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
