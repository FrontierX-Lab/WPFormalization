import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutPerturbedLocal
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBoundaryArea

/-! One height works for all chart pieces and all bounded horizontal curvature corrections. -/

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

def UniformPerturbations (N : Scalar hr 0) (H : Height hr) (w : Cutoff (domains hr)) : Prop :=
  ∀ R : ℝ, 0 ≤ R → ∃ b : V → ℝ, Integrable b ∧ (∀ x, 0 ≤ b x) ∧
    ∀ x ∈ smoothPart hr w, ∀ (j : ℕ) (A : Alt d₀ 2), ‖A‖ ≤ R →
      ‖liouville ((regular hr 0 ((N.metrics.gauge 0 H).truncate j)).val.val w.target x + A)‖ ≤
        b x

theorem compact_perturbation (N : Scalar hr 0) (H : Height hr) (w : Cutoff (domains hr))
    (h : ∀ p ∈ w.realSupport, ∀ R : ℝ, 0 ≤ R → PerturbedBound N H w.target p R) :
    UniformPerturbations N H w := by
  classical
  intro R hR
  have he (p : w.realSupport) :
      ∃ b : V → ℝ, Integrable b ∧ (∀ x, 0 ≤ b x) ∧ ∀ᶠ x in 𝓝 p.val,
        x ∈ smoothOpen hr w.target → ∀ (j : ℕ) (A : Alt d₀ 2), ‖A‖ ≤ R →
        ‖liouville ((regular hr 0 ((N.metrics.gauge 0 H).truncate j)).val.val w.target x + A)‖ ≤
          b x := by
    obtain ⟨b, U, ho, hp, hb, hd⟩ := h p p.property R hR
    have hs : MeasurableSet (U ∩ smoothOpen hr w.target) :=
      (ho.inter (smooth_open hr w.target)).measurableSet
    refine ⟨_, (integrable_indicator_iff hs).mpr hb.norm,
      indicator_nonneg (fun _ _ => norm_nonneg _), ?_⟩
    filter_upwards [ho.mem_nhds hp] with x hx hx' j A hA
    rw [indicator_of_mem (show x ∈ U ∩ smoothOpen hr w.target from ⟨hx, hx'⟩)]
    exact (hd x ⟨hx, hx'⟩ j A hA).trans (le_abs_self _)
  choose b hi hn hh using he
  obtain ⟨t, ht⟩ := w.compactReal.elim_nhds_subcover' _ fun x hx => hh ⟨x, hx⟩
  refine ⟨fun x => ∑ p ∈ t, b p x, integrable_finsetSum _ fun p _ => hi p,
    fun x => Finset.sum_nonneg fun p _ => hn p x, ?_⟩
  intro y hy j A hA
  obtain ⟨p, hp⟩ := mem_iUnion.mp (ht hy.1)
  obtain ⟨hp, hpy⟩ := mem_iUnion.mp hp
  exact (hpy hy.2 j A hA).trans
    (Finset.single_le_sum (f := fun p => b p y) (fun p _ => hn p y) hp)

end Boundary
end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
