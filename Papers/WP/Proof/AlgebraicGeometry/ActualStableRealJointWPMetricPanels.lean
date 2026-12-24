import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPMetricPanel

/-! Panel overlap and Jacobian control imply absolute integrability on each disk. -/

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

local notation "V" => RealModel (WP.dimension g n)

open Pieces
local notation "Idx" => Index (families hr)
local notation "d₀" => WP.dimension g n

open Pieces.Moving Pieces.Moving.FibreIntegral SmoothCurves
open scoped Real
namespace Boundary


local notation "O" => OpenPartialHomeomorph ℂ ℂ

variable {ι κ : Type} [Fintype ι] [Fintype κ]

structure Panels (f : ι → ℂ → ℝ) (b : κ → ℂ → ℝ) where
  coord : ι → κ → O
  smooth : ∀ i j, ∀ z ∈ (coord i j).source, DifferentiableAt ℝ (coord i j) z
  cover : ∀ i, ∀ᵐ z, f i z ≠ 0 → ∃ j, z ∈ (coord i j).target
  bound : ∀ j, ∀ᵐ z, (∑ i, panel (coord i j) (f i) z) ≤ b j z

theorem Panels.estimate {f : ι → ℂ → ℝ} {b : κ → ℂ → ℝ} (P : Panels f b)
    (hf : ∀ i, Measurable (f i)) (hb : ∀ j, Integrable (b j)) :
    (∀ i, Integrable (f i)) ∧ ‖∑ i, ∫ z, f i z‖ ≤ ∑ j, ∫ z, b j z := by
  let F (i : ι) (j : κ) := (P.coord i j).target.indicator (fun z => ‖f i z‖)
  have h (i : ι) (j : κ) := panel_integral (P.coord i j) (hf i) (P.smooth i j) (hb j)
    (by
      filter_upwards [P.bound j] with z hz
      exact (Finset.single_le_sum (f := fun l => panel (P.coord l j) (f l) z)
        (fun l _ => panel_nonneg _ _ _) (Finset.mem_univ i)).trans hz)
  have hi (i : ι) : Integrable (fun z => ∑ j, F i j z) :=
    integrable_finsetSum _ fun j _ => (h i j).2.1
  have hl (i : ι) : ∀ᵐ z, ‖f i z‖ ≤ ∑ j, F i j z := by
    filter_upwards [P.cover i] with z hz
    have hp (j : κ) : 0 ≤ F i j z := indicator_nonneg (fun _ _ => norm_nonneg _) _
    by_cases he : f i z = 0
    · rw [he, norm_zero]
      exact Finset.sum_nonneg fun j _ => hp j
    obtain ⟨j, hj⟩ := hz he
    refine le_trans ?_ (Finset.single_le_sum (f := fun l => F i l z)
      (fun l _ => hp l) (Finset.mem_univ j))
    simp only [F, indicator_of_mem hj, le_refl]
  refine ⟨fun i => (hi i).mono' (hf i).aestronglyMeasurable (hl i), ?_⟩
  have h' (i : ι) : ‖∫ z, f i z‖ ≤ ∑ j, ∫ z, panel (P.coord i j) (f i) z := by
    apply (norm_integral_le_of_norm_le (hi i) (hl i)).trans_eq
    rw [integral_finsetSum _ fun j _ => (h i j).2.1]
    exact Finset.sum_congr rfl fun j _ => (h i j).2.2
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => h' i).trans ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← integral_finsetSum _ fun i _ => (h i j).1]
  exact integral_mono_ae (integrable_finsetSum _ fun i _ => (h i j).1) (hb j) (P.bound j)

end Boundary
end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
