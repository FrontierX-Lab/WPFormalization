import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutVariableMass
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutVariableMeasurable

/-! Both physical and regularized cusp densities converge to the same restricted integral. -/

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


theorem original_mass (N : Scalar hr 0) (H : Height hr) (w : Cutoff (domains hr))
    (h : UniformPerturbations N H w)
    (a : κ → ℝ) (μ : κ → V → ℝ) (δ : ℕ → V → κ → ℝ)
    (A : V → κ → Alt d₀ 2) (hm : ∀ i, Measurable (μ i))
    (hb : AdmissibleWidths w a μ δ A) :
    let Ω := N.metrics.curvature 0 w.target
    Tendsto (fun j => ∫ x, varied a μ (δ j) w.realWeight Ω A x) atTop
      (𝓝 (∫ x, (retained a μ).indicator (fun y => w.realWeight y * liouville (Ω y)) x)) := by
  intro Ω
  refine varied_mass N H w h a μ δ A hm hb (fun _ => Ω) ?_ (fun _ _ =>
    Eventually.of_forall fun _ => rfl) ?_
  · intro j
    let G := N.metrics.gauge 0 H
    have hv : ContinuousOn (G.limit 0 w.target) (smoothPart hr w) := by
      intro x hx
      have hc := ((charts hr).C.smoothAt (smoothSlice hr 0).val w.target hx.2.1).continuousAt
      have hd := ((G.form_smooth w.target).contDiffAt
        ((smooth_open hr w.target).mem_nhds hx.2)).continuousAt_fderiv (by simp)
      have he : ContinuousAt (extDeriv (G.form w.target)) x :=
        (alternatizeUncurryFinCLM (n := 1) ℝ V ℝ).continuous.continuousAt.comp hd
      apply (hc.add he).continuousWithinAt.congr
      · exact fun _ hz => indicator_of_mem hz.2 _
      exact indicator_of_mem hx.2 _
    refine (hv.aestronglyMeasurable (smooth_measurable hr w)).congr ?_
    filter_upwards [ae_restrict_mem (smooth_measurable hr w)] with x hx
    exact N.metrics.limit_eq 0 H _ hx.2
  intro j x hx
  obtain ⟨k, hk⟩ := ((N.metrics.gauge 0 H).regular_eq 0 w.target hx.2).exists
  exact ⟨k, (N.metrics.limit_eq 0 H _ hx.2).symm.trans hk.symm⟩

def scale (a : κ → ℝ) (j : ℕ) (i : κ) := a i / ((j : ℝ) + 2)

omit [Fintype κ] in
theorem scale_pos {a : κ → ℝ} (ha : ∀ i, 0 < a i) (j : ℕ) (i : κ) :
    0 < scale a j i ∧ scale a j i ≤ a i / 2 := by
  unfold scale
  exact ⟨div_pos (ha _) (by positivity),
    div_le_div_of_nonneg_left (ha i).le zero_lt_two (le_add_of_nonneg_left (by positivity))⟩

omit [Fintype κ] in
theorem scale_tendsto {a : κ → ℝ} (ha : ∀ i, 0 < a i) (i : κ) :
    Tendsto (fun j => scale a j i) atTop (𝓝[>] (0 : ℝ)) := by
  apply tendsto_nhdsWithin_iff.mpr
  exact ⟨tendsto_const_nhds.div_atTop
    (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop),
    Eventually.of_forall fun j => (scale_pos ha j i).1⟩

theorem regularized_mass (N : Scalar hr 0) (H : Height hr) (w : Cutoff (domains hr))
    (h : UniformPerturbations N H w)
    (a : κ → ℝ) (ha : ∀ i, 0 < a i) (μ : κ → V → ℝ) (hm : ∀ i, Measurable (μ i)) :
    let G := N.metrics.gauge 0 H
    Tendsto (fun j => ∫ x, mask a (scale a j) μ x * (w.realWeight x *
      liouville ((regular hr 0 (G.truncate j)).val.val w.target x))) atTop
      (𝓝 (∫ x, (retained a μ).indicator
        (fun y => w.realWeight y * liouville (N.metrics.curvature 0 w.target y)) x)) := by
  intro G
  have hb : AdmissibleWidths w a μ (fun j _ => scale a j) 0 := by
    refine ⟨fun _ _ => measurable_const, fun j _ _ i => scale_pos ha j i,
      fun _ _ => scale_tendsto ha, fun _ => aestronglyMeasurable_const, 0,
      fun _ => le_rfl, ?_⟩
    intro j x hx i hi
    simp
  let Ω := fun j => (regular hr 0 (G.truncate j)).val.val w.target
  have hΩ (j) : AEStronglyMeasurable (Ω j) (volume.restrict (smoothPart hr w)) := by
    have hs : ContinuousOn (Ω j) (smoothPart hr w) :=
      ((regular hr 0 (G.truncate j)).val.property.1 w.target).continuousOn.mono
        fun _ hx => w.inside hx.1
    exact hs.aestronglyMeasurable (smooth_measurable hr w)
  have hL (x) (hx : x ∈ smoothPart hr w) :
      ∀ᶠ j in atTop, Ω j x = N.metrics.curvature 0 w.target x :=
    (G.regular_eq 0 w.target hx.2).mono fun j hj => hj.trans (N.metrics.limit_eq 0 H _ hx.2)
  simpa only [varied, Pi.zero_apply, smul_zero, Finset.sum_const_zero, add_zero] using
    varied_mass N H w h a μ _ _ hm hb Ω hΩ hL (fun j _ _ => ⟨j, rfl⟩)

end Boundary
end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
