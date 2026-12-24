import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutPerturbedProbe
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutSampleError

/-! Only the parts of the horizontal forms on the transition bands enter the mass bound. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set

variable {g n : ℕ} (hr : 2 < 2 * g + n)

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint
namespace Physical


open ContinuousAlternatingMap
namespace Boundary


open Pieces Pieces.Moving Pieces.Moving.FibreIntegral SmoothCurves Physical.Liouville
open scoped Real

variable {hr} {i : Index (families hr)} {x : RealModel (WP.dimension g n)}
  {N : Scalar hr 0}
local notation "V" => RealModel (WP.dimension g n)
local notation "d₀" => WP.dimension g n
local notation "J" => SmoothCurves.rotation d₀

open Surgery

variable {κ : Type} [Fintype κ]

def TransitionBound (w : Cutoff (domains hr)) (a : κ → ℝ) (μ : κ → V → ℝ) (A : ℕ → V → κ → Alt d₀
  2) : Prop :=
  ∀ i, ∃ B : ℝ, 0 ≤ B ∧ ∀ j,
    ContinuousOn (fun x => A j x i) (smoothPart hr w ∩ (μ i ⁻¹' Ico (a i / 2) (a i))) ∧
      ∀ x ∈ smoothPart hr w, μ i x ∈ Ico (a i / 2) (a i) → ‖A j x i‖ ≤ B

theorem transition_probe (N : Scalar hr 0) (H : Height hr) (w : Cutoff (domains hr))
    (h : UniformPerturbations N H w)
    (a : κ → ℝ) (μ : κ → V → ℝ) (A : ℕ → V → κ → Alt d₀ 2)
    (hm : ∀ i, Measurable (μ i)) (hA : TransitionBound w a μ A) (c : κ → ℝ) :
    let G := N.metrics.gauge 0 H
    let Ω := fun j => (regular hr 0 (G.truncate j)).val.val w.target
    let P := fun j x => probe (fun _ => w.realWeight) Ω (band a μ A) j x c
    ∃ B : ℝ, ∀ j, Integrable (P j) ∧ ∫ x, ‖P j x‖ ≤ B := by
  choose B hB hC using hA
  let F (j : ℕ) (x : V) := ∑ i, c i • band a μ A j x i
  refine weighted_perturbation N H w h F ?_
    (show 0 ≤ ∑ i, ‖c i‖ * B i from Finset.sum_nonneg
      (fun i _ => mul_nonneg (norm_nonneg _) (hB i))) ?_
  · intro j
    apply Finset.aestronglyMeasurable_fun_sum
    intro i _
    let S := μ i ⁻¹' Ico (a i / 2) (a i)
    have hs : MeasurableSet S := hm i measurableSet_Ico
    have he : (fun x => band a μ A j x i) = S.indicator (fun x => A j x i) := by
      funext x
      by_cases hx : x ∈ S
      · rw [indicator_of_mem hx, band, ite_eq_left (show μ i x ∈ _ from hx)]
      rw [indicator_of_notMem hx, band, ite_eq_right (show μ i x ∉ _ from hx)]
    have ha := (hC i j).1.aestronglyMeasurable (μ := volume)
      ((smooth_measurable hr w).inter hs)
    have ha' : AEStronglyMeasurable (fun x => band a μ A j x i)
        (volume.restrict (smoothPart hr w)) := by
      rw [he, aestronglyMeasurable_indicator_iff hs, Measure.restrict_restrict hs,
        inter_comm S]
      exact ha
    exact ha'.const_smul (c i)
  intro j x hx
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_smul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  unfold band
  split_ifs with hi
  · exact (hC i j).2 x hx hi
  · rw [norm_zero]
    exact hB i

end Boundary
end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
