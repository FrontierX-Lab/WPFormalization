import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneNormGerm
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneFlatFibreMetric

/-! On the smooth fibre the ambient log frame is harmonic in any flat disk. -/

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
open Plane Relative.Density

local notation "U" => familyCover S R hx he hY hZ

variable {i : Fin S.size} {z : ℂ}

omit [Smooth (P.curve j x).prestable.projection]
    [∀ a, SmoothOfRelativeDimension d (Y a).ground] in
theorem flat_disk (hz : z ∈ ball (0 : ℂ) (S.disk i).r)
    (h : F.FibreFlat m (D i).i ((D i).a z)) :
    LogFrame (logMetric m (D i).i ∘ (D i).a) z := by
  apply h z _ ((D i).analytic _ (ball_subset_closedBall hz)) rfl
  filter_upwards [isOpen_ball.eventually_mem hz] with w hw
  rw [(D i).projects w (ball_subset_closedBall hw),(D i).projects z (ball_subset_closedBall hz)]
  exact ⟨𝟙 _⟩

omit [∀ a, SmoothOfRelativeDimension d (Y a).ground] in
theorem flat_vertical (hz : z ∈ ball (0 : ℂ) (S.disk i).r)
    (h : F.FibreFlat m (D i).i ((D i).a z))
    {u : Model d × ℂ → ℝ}
    (hu : u =ᶠ[𝓝 (x, z)] logMetric m (D i).i ∘ (L i)) :
    LogFrame (restrict x u) z := by
  apply (flat_disk S m hz h).congr
  filter_upwards [((continuous_const.prodMk continuous_id).tendsto z).eventually hu,
    isOpen_ball.eventually_mem hz] with w hw hw'
  change u (x, w) = _
  change u (x, w) = logMetric m (D i).i ((L i) (x, w)) at hw
  rw [hw,(D i).sheet_at R hx he hY hZ (ball_subset_closedBall hw')]
  rfl

end System
end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
