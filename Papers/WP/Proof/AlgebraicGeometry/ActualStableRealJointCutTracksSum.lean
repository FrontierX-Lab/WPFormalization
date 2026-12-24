import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutTracksMass
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutFrequentRegular

/-! One invariant sequence of widths works on the whole finite cover. -/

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





theorem curvature_continuous (N : Scalar hr 0) (H : Height hr)
    (i : Index (families hr)) (x : V) (hx : x ∈ smoothOpen hr i) :
    ContinuousAt (N.metrics.curvature 0 i) x := by
  let G := N.metrics.gauge 0 H
  have hc := ((charts hr).C.smoothAt (smoothSlice hr 0).val i hx.1).continuousAt
  have hd := ((G.form_smooth i).contDiffAt
    ((smooth_open hr i).mem_nhds hx)).continuousAt_fderiv (by simp)
  have he : ContinuousAt (extDeriv (G.form i)) x :=
    (alternatizeUncurryFinCLM (n := 1) ℝ V ℝ).continuous.continuousAt.comp hd
  apply (hc.add he).congr_of_eventuallyEq
  filter_upwards [(smooth_open hr i).eventually_mem hx] with y hy
  exact (N.metrics.limit_eq 0 H _ hy).symm.trans (indicator_of_mem hy _)

theorem tracks_sum (N : Scalar hr 0) (H : Height hr) {m : ℕ}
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
  refine ⟨δ, ⟨hm, hp, hl, he⟩, tendsto_finsetSum _ fun b _ => ?_⟩
  refine tracks_mass N H _ (h b) ha _ _ _ (ht b) (Eventually.of_forall fun x hx =>
    (ht b x hx).tracks (curvature_continuous N H _ x hx.2) (hv b x hx)) _ (fun x hx j =>
    ⟨(hp _ x hx.2 j).1, (hp _ x hx.2 j).2.2⟩) (fun x hx => hl _ x hx.2) hC ?_
  intro x hx j
  have hj : 1 ≤ (j : ℝ) + 2 := by linarith [(Nat.cast_nonneg (α := ℝ) j)]
  exact ⟨(hq b x hx j).1.trans (div_le_self ha.le hj), (hq b x hx j).2.trans (div_le_self hC hj)⟩


end Boundary
end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
