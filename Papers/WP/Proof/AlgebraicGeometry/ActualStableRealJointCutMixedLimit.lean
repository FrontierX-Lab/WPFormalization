import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutSourceCircle

/-! An L¹ bound with moving, merely measurable perturbations on the smooth chart. -/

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


theorem mixed_limit (N : Scalar hr 0) (H : Height hr) (w : Cutoff (domains hr))
    (h : UniformPerturbations N H w) (A : V → Alt d₀ 2) (ha : ContinuousOn A w.realSupport) :
    let G := N.metrics.gauge 0 H
    let f := fun j x => w.realWeight x *
      liouville ((regular hr 0 (G.truncate j)).val.val w.target x + A x)
    let g := fun x => w.realWeight x * liouville (N.metrics.curvature 0 w.target x + A x)
    Integrable g ∧ Tendsto (fun j => ∫ x, f j x) atTop (𝓝 (∫ x, g x)) := by
  intro G f g
  obtain ⟨R,hR⟩ := w.compactReal.exists_bound_of_continuousOn ha
  obtain ⟨b,hb,hn,hv⟩ := h |R| (abs_nonneg R)
  obtain ⟨c,hc⟩ := w.compactReal.exists_bound_of_continuousOn w.smoothReal.continuous.continuousOn
  obtain ⟨_,hi⟩ := weighted_perturbation N H w h (fun _ => A)
    (fun _ => (ha.mono (fun _ hx => hx.1)).aestronglyMeasurable (smooth_measurable hr w))
    (abs_nonneg R) (fun _ x hx => (hR x hx.1).trans (le_abs_self _))
  have hm (j) : AEStronglyMeasurable (f j) volume := (hi j).1.aestronglyMeasurable
  have hle (j) : ∀ᵐ x, ‖f j x‖ ≤ |c| * b x := by
    filter_upwards [smooth_full hr w] with x hx
    by_cases hz : w.realWeight x = 0
    · simp only [f,hz,zero_mul,norm_zero]
      exact mul_nonneg (abs_nonneg _) (hn _)
    have hx' := hx (w.supportReal hz)
    unfold f
    rw [norm_mul]
    exact mul_le_mul ((hc _ hx'.1).trans (le_abs_self c))
      (hv x hx' j _ ((hR x hx'.1).trans (le_abs_self R))) (norm_nonneg _) (abs_nonneg _)
  have he : ∀ᵐ x, ∀ᶠ j in atTop, f j x = g x := by
    filter_upwards [smooth_full hr w] with x hx
    by_cases hz : w.realWeight x = 0
    · filter_upwards with j
      simp only [f,g,hz,zero_mul]
    have hx' := hx (w.supportReal hz)
    filter_upwards [G.regular_eq 0 w.target hx'.2] with j hj
    unfold f g
    rw [hj,N.metrics.limit_eq 0 H _ hx'.2]
  have hl : ∀ᵐ x, Tendsto (fun j => f j x) atTop (𝓝 (g x)) :=
    he.mono fun _ hx => tendsto_const_nhds.congr' (hx.mono fun _ hy => hy.symm)
  refine ⟨(hb.const_mul |c|).mono' (aestronglyMeasurable_of_tendsto_ae _ hm hl) ?_,
    tendsto_integral_of_dominated_convergence _ hm (hb.const_mul |c|) hle hl⟩
  filter_upwards [he,ae_all_iff.mpr hle] with x hx hx'
  obtain ⟨j,hj⟩ := hx.exists
  exact hj ▸ hx' j

end Boundary
end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
