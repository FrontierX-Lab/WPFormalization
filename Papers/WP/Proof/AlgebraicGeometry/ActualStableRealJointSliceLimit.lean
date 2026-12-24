import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointSlicePolynomial

/-! The top degree test can be made by local L¹ approximation.
Only the approximants need to extend smoothly through the singular curves. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale
variable {g n : ℕ} (hr : 2 < 2 * g + n)

open MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows

variable {N : ℕ} (U : (domains hr).FiniteCover N)
local notation "V" => RealModel (WP.dimension g n)

def weightedDensity (Ω : FormTwo hr) (k : Fin N) (z : V) : ℝ :=
  (U.normalized (comparisons hr) k).realWeight z *
    (topForm hr Ω).val.val (U.piece k).target z (Pi.basisFun ℝ (Fin (2 * WP.dimension g n))) /
      (WP.dimension g n).factorial

theorem weightedDensity_integrable (Ω : FormTwo hr) (k : Fin N) :
    Integrable (weightedDensity hr U Ω k) :=
  ((U.tracePartition (comparisons hr)).integrable_weight (topForm hr Ω).val k).div_const _

theorem weightedDensity_sum (Ω : FormTwo hr) :
    (∑ k, ∫ z, weightedDensity hr U Ω k z) = sliceIntegral hr Ω := by
  rw [sliceIntegral_chart hr Ω U, Finset.sum_div]
  exact Finset.sum_congr rfl fun _ _ => integral_div _ _

private theorem integral_of_error {X : Type} [MeasurableSpace X] {μ : Measure X}
    (u : ℕ → X → ℝ) (v : X → ℝ) (hu : ∀ j, Integrable (u j) μ) (hv : Integrable v μ)
    (h : Tendsto (fun j => ∫ x, ‖u j x - v x‖ ∂μ) atTop (𝓝 0)) :
    Tendsto (fun j => ∫ x, u j x ∂μ) atTop (𝓝 (∫ x, v x ∂μ)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) (fun j => ?_) h
  rw [← integral_sub (hu j) hv]
  exact norm_integral_le_integral_norm _

theorem local_limit_polynomial (w : FormTwo hr) (c : CuspLaw hr w) (L : Fin n → ℝ)
    (Ω : ℕ → FormTwo hr) (s : ∀ j, SliceLaw hr w (Ω j) L)
    (v : Fin N → V → ℝ) (hv : ∀ k, Integrable (v k))
    (h : ∀ k, Tendsto (fun j => ∫ z, ‖weightedDensity hr U (Ω j) k z - v k z‖) atTop (𝓝 0)) :
    (∑ k, ∫ z, v k z) =
      ∑ d ∈ WP.degreeTuples g n, geometricBracket (classesFromCusp hr w c) d *
        ∏ i, L i ^ (2 * d i) / ((4 : ℝ) ^ (d i) * (2 * d i + 1).factorial) := by
  have t : Tendsto (fun j => ∑ k, ∫ z, weightedDensity hr U (Ω j) k z) atTop
      (𝓝 (∑ k, ∫ z, v k z)) :=
    tendsto_finsetSum _ fun k _ => integral_of_error _ _ (fun j =>
      weightedDensity_integrable hr U (Ω j) k) (hv k) (h k)
  refine tendsto_nhds_unique t (tendsto_const_nhds.congr' (Eventually.of_forall fun j => ?_))
  exact ((weightedDensity_sum hr U (Ω j)).trans (slice_polynomial hr w (Ω j) c L (s j))).symm

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
