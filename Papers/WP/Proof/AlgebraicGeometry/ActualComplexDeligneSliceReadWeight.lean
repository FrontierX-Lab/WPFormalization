import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneCompleteSlices

/-! Continuous weights read across two systems of charts on a common slice. -/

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

variable {x' : Model d} [Smooth (P.curve j x').prestable.projection]
    {T : System F (P.curve j x')} {hx' : x' ∈ (P j).coordinates.domain}
    (h' : T.RegularSlice R hx' he hY hZ y)
    (i : Fin S.size) (l : Fin T.size)

local notation "D" => RegularSlice.disk h i
local notation "E" => RegularSlice.disk h' l
local notation "δ" => FamilySlice.change (D) (E)

def readWeight (w : ℂ → ℝ) : ℂ → ℝ :=
  (h.fullDisk i).readAcross (E) (S.disk i).pad w

theorem readWeight_cont {w : ℂ → ℝ} (hc : Continuous w) (hw : HasCompactSupport w)
    (hi : tsupport w ⊆ ball (0 : ℂ) (T.disk l).small.r) :
    Continuous (h.readWeight h' i l w) :=
  (h.fullDisk i).readAcross_continuous (E) (S.disk i).pad (S.disk i).pad_lt hc hw hi

theorem readWeight_eq (w : ℂ → ℝ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) (S.disk i).small.r) :
    h.readWeight h' i l w z = (E).visible w ((D).point z) := by
  rw [readWeight,FamilySlice.readAcross,(S.disk i).pad.one_of_mem_closedBall
    (ball_subset_closedBall hz),one_mul]
  rfl

theorem readWeight_mem {w : ℂ → ℝ} {z : ℂ} (hz : z ∈ ball (0 : ℂ) (S.disk i).small.r)
    (hw : h.readWeight h' i l w z ≠ 0) : z ∈ (δ).source := by
  rw [h.readWeight_eq h' i l w hz] at hw
  obtain ⟨t,ht,heq,_⟩ := (E).visible_in hw
  exact ⟨hz,t,ht,heq⟩

theorem readWeight_change (v w : ℂ → ℝ) {z : ℂ} (hz : z ∈ (δ).source) :
    h.readWeight h' i l w z = w ((δ) z) ∧ v z = h'.readWeight h l i v ((δ) z) := by
  obtain ⟨ht,heq⟩ := (D).moves (E) hz
  rw [show (δ) z = (D).transfer (E) z from rfl, h.readWeight_eq h' i l w hz.1,
    h'.readWeight_eq h l i v ht]
  exact ⟨by rw [heq,(E).visible_at w ht],by rw [← heq,(D).visible_at v hz.1]⟩

theorem readWeight_sum {w : Fin T.size → ℂ → ℝ} (hc : h'.Complete w)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) (S.disk i).small.r) :
    ∑ l, h.readWeight h' i l (w l) z = 1 := by
  simp only [h.readWeight_eq h' i _ _ hz]
  exact hc.2 ⟨_,h.on_ground i hz⟩ (h.ground i hz).1

end RegularSlice

end System
end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
