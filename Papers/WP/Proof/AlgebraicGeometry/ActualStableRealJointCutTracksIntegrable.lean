import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutTracksSum

/-! Absolute integrability for each member of a turning sequence. -/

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




theorem tracks_integrable (N : Scalar hr 0) (H : Height hr) (w : Cutoff (domains hr))
    (h : UniformPerturbations N H w)
    {a : ℝ} (ha : 0 < a) (μ : V → ℝ) (θ : V → Alt d₀ 1) (A : V → Alt d₀ 2)
    (ht : ∀ x ∈ smoothPart hr w, BandActive a μ θ A x)
    (hv : ∀ᵐ x, x ∈ smoothPart hr w → Tracks a μ θ A (N.metrics.curvature 0 w.target x) x)
    (δ : ℕ → V → ℝ)
    (hp : ∀ x ∈ smoothPart hr w, ∀ j, 0 < δ j x ∧ ContDiffAt ℝ ∞ (δ j) x)
    {C : ℝ} (hC : 0 ≤ C)
    (hq : ∀ x ∈ smoothPart hr w, ∀ j, δ j x * Surgery.angleSize a μ θ A x ≤ a ∧
      ‖fderiv ℝ (δ j) x‖ * Surgery.angleSize a μ θ A x ≤ C) :
    let Ω := N.metrics.curvature 0 w.target
    ∀ j, Integrable (fun x => w.realWeight x * liouville (Ω x + turn a μ (δ j) θ A x)) := by
  intro Ω
  obtain ⟨D, hD, hd⟩ := slope_bound
  obtain ⟨B, hB, hb⟩ := factor_bound
  obtain ⟨b, hi, hn, he⟩ := h (a + 2 * D * C) (by positivity)
  obtain ⟨c, hw⟩ := w.compactReal.exists_bound_of_continuousOn w.smoothReal.continuous.continuousOn
  intro j
  refine (((hi.const_mul (B + 2)).const_mul |c|).mono'
    (turn_measurable N H w ht (fun x hx => hp x hx j)) ?_)
  filter_upwards [smooth_full hr w, hv] with x hx hv'
  by_cases hw' : w.realWeight x = 0
  · rw [hw', zero_mul, norm_zero]
    have := hn x
    positivity
  have hs := hx (w.supportReal hw')
  rw [norm_mul]
  refine mul_le_mul ((hw x hs.1).trans (le_abs_self c)) ?_ (norm_nonneg _) (abs_nonneg _)
  refine (hv' hs).bound (hp x hs j).2 (hp x hs j).1 ha hC hD hB hd hb (hq x hs j).1 (hq x hs
    j).2 (hn x) ?_
  obtain ⟨k, hk⟩ := ((N.metrics.gauge 0 H).regular_eq 0 w.target hs.2).exists
  rw [(N.metrics.limit_eq 0 H _ hs.2).symm.trans hk.symm]
  exact he x hs k

theorem tracks_sum_integrable (N : Scalar hr 0) (H : Height hr) {m : ℕ}
    (W : (domains hr).FiniteCover m)
    (h : ∀ b, UniformPerturbations N H (W.normalized (comparisons hr) b))
    {a : ℝ} (ha : 0 < a) (μ : Fin m → V → ℝ)
    (θ : Index (families hr) → V → Alt d₀ 1) (A : Index (families hr) → V → Alt d₀ 2)
    (ht : ∀ b, ∀ x ∈ smoothPart hr (W.piece b),
      BandActive a (μ b) (θ (W.piece b).target) (A (W.piece b).target) x)
    (hv : ∀ b, ∀ x ∈ smoothPart hr (W.piece b), ∃ᶠ y in 𝓝 x,
      Turns a (μ b) (θ (W.piece b).target) (A (W.piece b).target)
        (N.metrics.curvature 0 (W.piece b).target y) y) :
    ∃ δ, Shrinks (hr := hr) a δ ∧
      (∀ j b, Integrable (fun x => (W.normalized (comparisons hr) b).realWeight x *
        liouville (N.metrics.curvature 0 (W.piece b).target x +
          turn a (μ b) (δ (W.piece b).target j) (θ (W.piece b).target) (A (W.piece b).target) x))) ∧
      Tendsto (fun j => ∑ b, ∫ x, (W.normalized (comparisons hr) b).realWeight x *
        liouville (N.metrics.curvature 0 (W.piece b).target x +
          turn a (μ b) (δ (W.piece b).target j) (θ (W.piece b).target) (A (W.piece b).target) x))
        atTop (𝓝 (∑ b, ∫ x, {x | a ≤ μ b x}.indicator (fun y =>
          (W.normalized (comparisons hr) b).realWeight y *
            liouville (N.metrics.curvature 0 (W.piece b).target y)) x)) := by
  let R := fun b => Surgery.angleSize a (μ b) (θ (W.piece b).target) (A (W.piece b).target)
  have hb : ∀ b, ∀ x ∈ smoothPart hr (W.piece b), ∃ C, ∀ᶠ y in 𝓝 x,
      y ∈ smoothPart hr (W.piece b) → R b y ≤ C := by
    intro b x hx
    obtain ⟨C, hC⟩ := (ht b x hx).local_bound
    exact ⟨C, hC.mono fun _ hy _ => hy⟩
  obtain ⟨δ, C, hC, hm, hp, hl, he, hq⟩ := invariant_width W R
    (fun b x _ => angleSize_pos _ _ _ _ _) hb ha
  have hj (b) (x) (hx : x ∈ smoothPart hr (W.piece b)) (j) :
      δ (W.piece b).target j x * R b x ≤ a ∧
      ‖fderiv ℝ (δ (W.piece b).target j) x‖ * R b x ≤ C := by
    have hu : 1 ≤ (j : ℝ) + 2 := by linarith [(Nat.cast_nonneg (α := ℝ) j)]
    exact ⟨(hq b x hx j).1.trans (div_le_self ha.le hu), (hq b x hx j).2.trans (div_le_self hC hu)⟩
  refine ⟨δ, ⟨hm, hp, hl, he⟩, fun j b => ?_, tendsto_finsetSum _ fun b _ => ?_⟩
  · refine tracks_integrable N H _ (h b) ha _ _ _ (ht b) (Eventually.of_forall fun x hx =>
      (ht b x hx).tracks (curvature_continuous N H _ x hx.2) (hv b x hx)) _ (fun x hx n =>
      ⟨(hp _ x hx.2 n).1, (hp _ x hx.2 n).2.2⟩) hC (hj b) j
  refine tracks_mass N H _ (h b) ha _ _ _ (ht b) (Eventually.of_forall fun x hx =>
    (ht b x hx).tracks (curvature_continuous N H _ x hx.2) (hv b x hx)) _ (fun x hx j =>
    ⟨(hp _ x hx.2 j).1, (hp _ x hx.2 j).2.2⟩) (fun x hx => hl _ x hx.2) hC (hj b)

end Boundary
end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
