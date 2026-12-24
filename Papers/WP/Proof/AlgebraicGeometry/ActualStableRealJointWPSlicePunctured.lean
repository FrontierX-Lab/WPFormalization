import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPMetricPuncturedChanges
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneMatchOnSlice

/-! Split an absolutely integrable fibre density across two complete moving slices. -/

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

local notation "δ" a:max b:max =>
  FamilySlice.change (RegularSlice.disk h a) (RegularSlice.disk h' b)

open StableReal.Joint.Physical.Boundary MeasureTheory

theorem split_slices (A : Density.Partition (Fin S.size)) (B : Density.Partition (Fin T.size))
    (ha : h.Complete A.wt) (hb : h'.Complete B.wt)
    (f : Fin S.size → ℂ → ℝ) (g : Fin T.size → ℂ → ℝ)
    (hf : ∀ i, Integrable (fun z => A.wt i z * f i z))
    (hg : ∀ l, Integrable (fun z => B.wt l z * g l z))
    (hc : ∀ i l z, z ∈ (δ i l).source → (δ i l) z ≠ 0 →
      f i z = |(fderiv ℝ (δ i l) z).det| * g l ((δ i l) z)) :
    (∑ i, ∫ z, A.wt i z * f i z) = ∑ l, ∫ z, B.wt l z * g l z := by
  have hs i z (hz : A.wt i z ≠ 0) := ha.1 i (subset_tsupport _ hz)
  have ht l z (hz : B.wt l z ≠ 0) := hb.1 l (subset_tsupport _ hz)
  have hu i := split_integral (hf i) (fun l => h.readWeight h' i l (B.wt l))
    (fun l => h.readWeight_cont h' i l (B.continuous l) (B.compact l) (hb.1 l))
    (fun _ => (S.disk i).pad.hasCompactSupport.mul_right)
    (fun z hz => h.readWeight_sum h' i hb (hs _ _ (left_ne_zero_of_mul hz)))
  have hv l := split_integral (hg l) (fun i => h'.readWeight h l i (A.wt i))
    (fun i => h'.readWeight_cont h l i (A.continuous i) (A.compact i) (ha.1 i))
    (fun _ => (T.disk l).pad.hasCompactSupport.mul_right)
    (fun z hz => h'.readWeight_sum h l ha (ht _ _ (left_ne_zero_of_mul hz)))
  simp_rw [hu, hv]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => ?_
  refine punctured_pair (δ i l)
    (fun _ hz => ((h.disk i).holomorphic (h'.disk l) hz).1.differentiableAt)
    (fun z hz => h.readWeight_mem h' i l (hs _ _ (left_ne_zero_of_mul
      (left_ne_zero_of_mul hz))) (right_ne_zero_of_mul hz))
    (fun z hz => h'.readWeight_mem h l i (ht _ _ (left_ne_zero_of_mul
      (left_ne_zero_of_mul hz))) (right_ne_zero_of_mul hz)) ?_
  intro z hz _ hn
  obtain ⟨hu', hv'⟩ := h.readWeight_change h' i l (A.wt i) (B.wt l) hz
  rw [hu', ← hv', hc i l z hz hn]
  ring

end RegularSlice
end System
end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
