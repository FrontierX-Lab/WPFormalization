import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneSliceVisible

/-! Continuity of the weight transferred to another family slice and cut off there. -/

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

namespace FamilySlice

variable {y : Model d} (D E : FamilySlice P j y)

variable {w : ℂ → ℝ}

theorem visible_continuous (hc : Continuous w) (hw : HasCompactSupport w)
    (hi : tsupport w ⊆ ball (0 : ℂ) E.radius)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) D.radius) :
    ContinuousAt (E.visible w ∘ D.point) z := by
  by_cases h : z ∈ D.overlap E
  · apply (hc.continuousAt.comp (D.holomorphic E h).1.continuousAt).congr_of_eventuallyEq
    filter_upwards [(D.overlap_open E).eventually_mem h] with t ht
    obtain ⟨hm,he⟩ := D.moves E ht
    simp only [Function.comp_apply,he,E.visible_at w hm]
  exact (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq (D.visible_zero E hw hi hz h)

def readAcross (p : ContDiffBump (0 : ℂ)) (w : ℂ → ℝ) (z : ℂ) : ℝ :=
  p z * E.visible w (D.point z)

theorem readAcross_continuous (p : ContDiffBump (0 : ℂ)) (hp : p.rOut < D.radius)
    (hc : Continuous w) (hw : HasCompactSupport w)
    (hi : tsupport w ⊆ ball (0 : ℂ) E.radius) : Continuous (D.readAcross E p w) := by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : z ∈ ball (0 : ℂ) D.radius
  · exact p.continuous.continuousAt.mul (D.visible_continuous E hc hw hi hz)
  have hn : z ∉ tsupport p := by rw [p.tsupport_eq]; exact fun h => hz (closedBall_subset_ball hp h)
  apply (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq
  filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hn] with t ht
  rw [readAcross, show p t = 0 from ht,zero_mul]

end FamilySlice

end System
end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
