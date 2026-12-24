import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCuffInput

/-! Fatou's lemma for nonnegative majorants with a common integral. -/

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

variable {E : Type} [MeasureSpace E]

theorem fatou_bound {s : Set E} (hs : MeasurableSet s) {f : E → ℝ}
    (hm : AEStronglyMeasurable f (volume.restrict s))
    (r : ℕ → E → ℝ) (c : ℝ) (hr : ∀ j, Integrable (r j))
    (hn : ∀ j x, 0 ≤ r j x) (hc : ∀ j, (∫ x, r j x) = c)
    (he : ∀ x ∈ s, ∀ᶠ j in atTop, ‖f x‖ ≤ r j x) : IntegrableOn f s := by
  refine ⟨hm, (hasFiniteIntegral_iff_norm f).mpr ?_⟩
  let t (j : ℕ) (x : E) := ENNReal.ofReal (r j x)
  have ht (j : ℕ) : AEMeasurable (t j) volume := (hr j).aemeasurable.ennreal_ofReal
  have hu (j : ℕ) : (∫⁻ x, t j x) = ENNReal.ofReal c :=
    (ofReal_integral_eq_lintegral_ofReal (hr j) (Eventually.of_forall (hn j))).symm.trans
      (congrArg _ (hc j))
  refine lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r := c))
  have h := lintegral_liminf_le' (u := atTop) ht
  simp_rw [hu, liminf_const] at h
  refine le_trans ?_ ((setLIntegral_le_lintegral s _).trans h)
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_mem hs] with x hx
  exact le_liminf_of_le (h := (he x hx).mono fun _ hj => ENNReal.ofReal_le_ofReal hj)

end Boundary
end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
