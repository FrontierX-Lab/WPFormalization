import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetDiskMixedHeight
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetDiskVerticalArea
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


omit [Smooth (P.curve j x).prestable.projection] [∀ a, SmoothOfRelativeDimension d (Y a).ground]
    [∀ a, LocallyOfFiniteType (Z a).ground] in
theorem mixed_expand (i : Fin S.size) (l : Fin T.size) {z : ℂ} (hz : z ∈ (δ i l).source) :
    z ∈ (D i).overlap (E l) ∧ (D i).transfer (E l) z = (δ i l) z := by
  change z ∈ (D i).small.overlap (E l).small at hz
  obtain ⟨ht,he⟩ := (D i).small.moves (E l).small hz
  have ha := ball_subset_ball (D i).small_lt.le hz.1
  have hb := ball_subset_ball (E l).small_lt.le ht
  exact ⟨⟨ha,_,hb,he⟩,(D i).transfer_eq (E l) ha hb he⟩

local notation "K" i:max l:max => Patch.movingChange (S.patch i) (T.patch l) R hx he hY hZ

def mixed_change (i : Fin S.size) (l : Fin T.size) : Relative.Change (Hermitian.J d) x where
  coord := δ i l
  F := (K i l).F
  fst := (K i l).fst
  fibre z hz := ((K i l).fibre z (S.mixed_expand T i l hz).1).trans
    (congrArg (Prod.mk x) (S.mixed_expand T i l hz).2)
  hol _ hz := ((D i).small.transfer_analytic (E l).small hz).differentiableAt
  smooth z hz := (K i l).smooth z (S.mixed_expand T i l hz).1
  linear z hz := (K i l).linear z (S.mixed_expand T i l hz).1

end System
end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
