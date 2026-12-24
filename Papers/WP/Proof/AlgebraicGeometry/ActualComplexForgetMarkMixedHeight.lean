import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetMarkMixedValue
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneRelativeDifference
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetDiskCrossDensity

/-! Metric compatibility of isolated gauges from different families of disks. -/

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

local notation "base" => StableMarkedFamilyOver.family (P.family j)
local notation "G" => cartesianStableFamily base p
local notation "I" => ActualStableLogarithmicFiniteFramesArbitraryBase.size
  (actualStableLogarithmicFiniteFrames_arbitraryBase G)
local notation "D" r => System.patch S r
local notation "K" r => closedBall (0 : ℂ) (Disk.r (S.disk r))
local notation "t" r => Patch.lifted (D r) R hx p s hs
local notation "L" r => Patch.sheet (D r) R hx he hY hZ
local notation "N" r:max l:max => Patch.cross (D r) (T.patch l) R hx he hY hZ

local notation "𝒟" r => Patch.awaySet (D r) R hx p s hs
local notation "A₀" r => Patch.extendAway (D r) R hx p s hs

variable [IsOpenImmersion p]
    [Smooth (cartesianStableFamily (P.family j).family p).prestable.projection]


local notation "C₀" => Pieces.curve P j x
local notation "Λ" => fun r => Patch.logarithmic (D r) R hx p s hs


local notation "E" l => System.patch T l
local notation "K₁" l => closedBall (0 : ℂ) (Disk.r (T.disk l))
local notation "t₁" l => Patch.lifted (E l) R hx p s hs
local notation "L₁" l => Patch.sheet (E l) R hx he hY hZ
local notation "𝒟₁" l => Patch.awaySet (E l) R hx p s hs
local notation "A₁" l => Patch.extendAway (E l) R hx p s hs
local notation "Λ₁" => fun l => Patch.logarithmic (E l) R hx p s hs

variable (hS : S.Isolates (Set.range (P.curve j x).prestable.marks))
    (hT : T.Isolates (Set.range (P.curve j x).prestable.marks))

local notation "H₀" => System.isolatedGauge S R hx p s hs he hY hZ m hS
local notation "H₁" => System.isolatedGauge T R hx p s hs he hY hZ m hT

open Moving Moving.FibreIntegral Moving.FibreIntegral.Relative
open Relative.Density
local notation "U" => System.familyCover S R hx he hY hZ
local notation "W" => System.familyCover T R hx he hY hZ
local notation "δ" i:max j:max => Disk.change (Disk.small (S.disk i)) (Disk.small (T.disk j))

theorem mixed_follows {q : PowerPair G} {f : Relative.Field (U)}
    {f' : Relative.Field (W)} {φ : ℝ → ℝ}
    (hf : (H₀).Follows q f φ) (hf' : (H₁).Follows q f' φ)
    (i : Fin S.size) (l : Fin T.size) (z : ℂ) (hz : z ∈ (δ i l).source) :
    f.val i (x,z) = f'.val l (x,(δ i l) z) := by
  obtain ⟨hd,heq⟩ := S.mixed_expand T i l hz
  obtain ⟨ht,_⟩ := (S.disk i).moves (T.disk l) hd
  have hr := ball_subset_closedBall hd.1
  have hl := ball_subset_closedBall ht
  rw [← heq, (hf i z hr).self_of_nhds, (hf' l _ hl).self_of_nhds]
  simp only [Function.comp_apply, (D i).sheet_at R hx he hY hZ hr,
    (E l).sheet_at R hx he hY hZ hl,
    S.mixed_value T R hx p s hs he hY hZ m hS hT q i l z hd]

theorem isolated_height {v q : PowerPair G} {g f : Relative.Field (U)}
    {g' f' : Relative.Field (W)} {η φ : ℝ → ℝ}
    {a : Relative.Curvature (U)} {a' : Relative.Curvature (W)}
    (ha : S.Framed R hx he hY hZ m a) (ha' : T.Framed R hx he hY hZ m a')
    (hg : (H₀).Follows v g η) (hg' : (H₁).Follows v g' η)
    (hf : (H₀).Follows q f φ) (hf' : (H₁).Follows q f' φ) :
    (Display.full g a f).potential x = (Display.full g' a' f').potential x := by
  apply S.mixed_height T R hx he hY hZ
  intro i l z hz
  exact ⟨S.mixed_follows T R hx p s hs he hY hZ m hS hT hg hg' i l z hz,
    S.mixed_follows T R hx p s hs he hY hZ m hS hT hf hf' i l z hz,
    S.mixed_curvature T R hx he hY hZ m ha ha' i l z hz⟩

end System
end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
