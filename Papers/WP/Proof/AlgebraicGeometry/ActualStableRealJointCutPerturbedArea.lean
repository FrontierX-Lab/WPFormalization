import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutPerturbedCompact
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBoundaryArea

/-! The same regularization controls the original volume and its curvature perturbations. -/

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

theorem perturbed_area (h : 2 < 2 * g + n) {m : ℕ} (W : (domains h).FiniteCover m)
    (P : Scalar h 0) (hp : ∀ i, ∀ x ∈ smoothOpen h i, Semipositive P i x)
    (hb : ∀ i, ∀ p ∈ (charts h).C.chart i, p ∉ smoothOpen h i →
      ∃ B : ℝ, ∀ᶠ x in 𝓝 p, x ∈ smoothOpen h i → ‖P.value i x‖ ≤ B) :
    ∃ H : Height h, (∀ i, UniformPerturbations P H (W.piece i)) ∧
      ∀ i, ∀ p ∈ (W.piece i).realSupport, p ∉ smoothOpen h (W.piece i).target →
        (P.metrics.gauge 0 H).AreaBound 0 (W.piece i).target p := by
  obtain ⟨H, hH⟩ := height_potential_strict h W
  have hl (i) (p) (hu : p ∈ (W.piece i).realSupport) (R : ℝ) (hR : 0 ≤ R) :
      PerturbedBound P H (W.piece i).target p R := by
    obtain ⟨s, K, _, hs⟩ := hH i p hu
    have hd : ∃ D : ℝ, ∀ᶠ x in 𝓝 p,
        x ∈ smoothOpen h (W.piece i).target → ‖P.value (W.piece i).target x‖ ≤ D := by
      by_cases hx : p ∈ smoothOpen h (W.piece i).target
      · refine ⟨‖P.value (W.piece i).target p‖ + 1, ?_⟩
        filter_upwards [(P.smooth _ p hx).continuousAt.norm.eventually
          (gt_mem_nhds (lt_add_one _))] with x hx' _ using hx'.le
      exact hb _ p ((W.piece i).inside hu) hx
    obtain ⟨D, hd⟩ := hd
    exact local_perturbation ((W.piece i).inside hu) (hp _) H hR hd hs
  refine ⟨H, fun i => compact_perturbation P H _ (hl i), ?_⟩
  intro i p hu _
  obtain ⟨b, U, ho, hp, hi, hh⟩ := hl i p hu 0 le_rfl
  refine ⟨b, U, ho, hp, hi, fun x hx j => ?_⟩
  simpa only [add_zero] using hh x hx j 0 (norm_zero.trans_le le_rfl)

end Boundary
end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
