import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPMetricVariationChange

/-! Integral comparisons can discard both exceptional centres independently. -/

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


theorem punctured_pair {f g : ℂ → ℝ} (δ : OpenPartialHomeomorph ℂ ℂ)
    (hd : ∀ z ∈ δ.source, DifferentiableAt ℂ δ z)
    (hf : ∀ z, f z ≠ 0 → z ∈ δ.source) (hg : ∀ z, g z ≠ 0 → z ∈ δ.target)
    (he : ∀ z ∈ δ.source, z ≠ 0 → δ z ≠ 0 → f z = |(fderiv ℝ δ z).det| * g (δ z)) :
    (∫ z, f z) = ∫ z, g z := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun z hz => not_ne_iff.mp (mt (hf z) hz)),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun z hz => not_ne_iff.mp (mt (hg z) hz)),
    integral_target_eq_integral_abs_det_fderiv_smul volume
      (fun z hz => ((hd z hz).restrictScalars ℝ).hasFDerivAt)]
  apply integral_congr_ae
  have he' (w : ℂ) : ∀ᵐ z ∂volume, z ≠ w :=
    ae_iff.mpr (by simp)
  filter_upwards [ae_restrict_mem δ.open_source.measurableSet, ae_restrict_of_ae
    (he' (0 : ℂ)), ae_restrict_of_ae (he' (δ.symm 0))]
    with z hz hn hx
  exact he z hz hn fun h => hx ((δ.left_inv hz).symm.trans (congrArg δ.symm h))

theorem split_integral {ι : Type} [Fintype ι] {f : ℂ → ℝ} (hf : Integrable f)
    (w : ι → ℂ → ℝ) (hc : ∀ i, Continuous (w i)) (hk : ∀ i, HasCompactSupport (w i))
    (hs : ∀ z, f z ≠ 0 → (∑ i, w i z) = 1) :
    (∫ z, f z) = ∑ i, ∫ z, f z * w i z := by
  have hi (i : ι) : Integrable (fun z => f z * w i z) := by
    obtain ⟨C,hC⟩ := (hk i).exists_bound_of_continuous (hc i)
    simpa only [mul_comm] using hf.bdd_mul (hc i).aestronglyMeasurable
      (Eventually.of_forall hC)
  rw [← integral_finsetSum _ (fun i _ => hi i)]
  apply integral_congr_ae
  filter_upwards with z
  rw [← Finset.mul_sum]
  by_cases h : f z = 0
  · simp [h]
  rw [hs z h, mul_one]

end Boundary
end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
