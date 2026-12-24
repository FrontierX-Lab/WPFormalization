import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneSliceChange
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneReadAcross
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetDiskFibrePartition
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreDensityChange

/-! Compare compactly supported disk weights on the whole curve. -/

noncomputable section
set_option autoImplicit false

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

variable {j : Index Y}
local notation "base" => StableMarkedFamilyOver.family (P.family j)
local notation "X" => PointedPrestableFamily.curve (StableMarkedCurveFamily.prestable base)
local notation "pr" => PointedPrestableFamily.projection (StableMarkedCurveFamily.prestable base)
local notation "Total" => Model d × ℂ
local notation "Place" => Point (X)
local notation "coords" => FramedChart.coordinates (P j)

variable {x : Model d}
    (S : System F (P.curve j x)) (R : P.Pairs) (hx : x ∈ (P j).coordinates.domain)
    (he : e = d + 1) (hY : chartAtlas Y) (hZ : chartAtlas Z)
    [Smooth (P.curve j x).prestable.projection]
    [∀ a, SmoothOfRelativeDimension d (Y a).ground]

local notation "H" i => Patch.familyPoint (S.patch i) R hx he hY hZ
local notation "K" i => Patch.recover (S.patch i) R hx he hY hZ

open Moving Moving.FibreIntegral Moving.FibreIntegral.Relative

namespace RegularSlice

variable {S R hx he hY hZ} {y : Model d} (h : S.RegularSlice R hx he hY hZ y)

def fullDisk (i : Fin S.size) : FamilySlice P j y where
  «H» := (H i)
  inv := (K i)
  radius := (S.disk i).r
  germ _ hz := h _ _ (ball_subset_closedBall hz)

theorem ground (i : Fin S.size) {z : ℂ} (hz : z ∈ ball (0 : ℂ) (S.disk i).small.r) :
    (h.disk i).point z ≫ pr = (coords).point y ∧ y ∈ (coords).domain := by
  have hm := ((h.disk i).germ z hz).1.self_of_nhds
  exact ⟨hm.2,hm.1⟩

theorem on_ground (i : Fin S.size) {z : ℂ} (hz : z ∈ ball (0 : ℂ) (S.disk i).small.r) :
    (h.disk i).point z ≫ pr ≫ (P.family j).ground = 𝟙 _ := by
  obtain ⟨hp,hy⟩ := h.ground i hz
  rw [← Category.assoc,hp]
  exact (P j).coordinates.ground_eq hy

def Complete (w : Fin S.size → ℂ → ℝ) : Prop :=
  (∀ i, tsupport (w i) ⊆ ball (0 : ℂ) (S.disk i).small.r) ∧
  ∀ t : Rational (pr ≫ (P.family j).ground), t.val ≫ pr = (coords).point y →
    ∑ i, (h.disk i).visible (w i) t.val = 1

theorem Complete.sum {w : Fin S.size → ℂ → ℝ} (hc : h.Complete w) : ∀ t : Point (X),
    t ≫ pr = (coords).point y → y ∈ (coords).domain →
      ∑ i, (h.disk i).visible (w i) t = 1 := by
  intro t ht hy
  exact hc.2 ⟨t,by rw [← Category.assoc,ht]; exact (P j).coordinates.ground_eq hy⟩ ht

end RegularSlice

end System
end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
