import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutPerturbedBand
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutSampleError

/-! Whole-chart convergence for the simultaneous smooth corrections with horizontal curvature. -/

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

theorem transition_mass (N : Scalar hr 0) (H : Height hr) (w : Cutoff (domains hr))
    (h : UniformPerturbations N H w)
    (a : κ → ℝ) (μ : κ → V → ℝ) (A : ℕ → V → κ → Alt d₀ 2)
    (hm : ∀ i, Measurable (μ i)) (hA : TransitionBound w a μ A)
    (ha : ∀ i, 0 < a i) (δ : ℕ → κ → ℝ)
    (hδ : ∀ i, Tendsto (fun n => δ n i) atTop (𝓝[>] (0 : ℝ))) :
    let G := N.metrics.gauge 0 H
    let Ω := fun j => (regular hr 0 (G.truncate j)).val.val w.target
    Tendsto (fun j => (∫ x, bent a δ μ (fun _ => w.realWeight) Ω A j x) -
      ∫ x, mask a (δ j) μ x * (w.realWeight x * liouville (Ω j x))) atTop (𝓝 0) := by
  intro G Ω
  have hi := transition_probe N H w h a μ A hm hA
  obtain ⟨hb, ht⟩ := band_l1 (ν := volume) hm hδ a ha (fun _ => w.realWeight) Ω A
    zero_lt_one (fun c _ => hi c)
  obtain ⟨C, hC⟩ := hi 0
  apply squeeze_zero_norm' _ ht
  filter_upwards [hb] with j hj
  have hbase : Integrable (fun x => w.realWeight x * liouville (Ω j x)) := by
    simpa only [probe, Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero] using (hC j).1
  rw [← integral_sub hj (mask_integrable hm hbase a _)]
  exact norm_integral_le_integral_norm _

end Boundary
end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
