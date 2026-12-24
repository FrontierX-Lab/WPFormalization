import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutTurnMass
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutWidthInvariant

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




def Shrinks (a : ℝ) (δ : Index (families hr) → ℕ → V → ℝ) : Prop :=
  (∀ i j, Measurable (δ i j)) ∧
  (∀ i, ∀ x ∈ smoothOpen hr i, ∀ j, 0 < δ i j x ∧ δ i j x ≤ a / 2 ∧
    ContDiffAt ℝ ∞ (δ i j) x) ∧
  (∀ i, ∀ x ∈ smoothOpen hr i, Tendsto (fun j => δ i j x) atTop (𝓝[>] (0 : ℝ))) ∧
  (∀ e x, x ∈ (charts hr).C.overlap e → x ∈ smoothOpen hr ((charts hr).C.source e) →
    ∀ j, δ ((charts hr).C.source e) j x =
      δ ((charts hr).C.target e) j ((charts hr).C.arrow e x))

theorem circle_turn_sum (N : Scalar hr 0) (H : Height hr) {m : ℕ}
    (W : (domains hr).FiniteCover m)
    (h : ∀ b, UniformPerturbations N H (W.normalized (comparisons hr) b))
    {a : ℝ} (ha : 0 < a) (μ : Fin m → V → ℝ)
    (θ : Index (families hr) → V → Alt d₀ 1) (A : Index (families hr) → V → Alt d₀ 2)
    (ht : ∀ b, ∀ x ∈ smoothPart hr (W.piece b),
      BandActive a (μ b) (θ (W.piece b).target) (A (W.piece b).target) x)
    (hv : ∀ b, ∀ᵐ x, x ∈ smoothPart hr (W.piece b) →
      Turns a (μ b) (θ (W.piece b).target) (A (W.piece b).target)
        (N.metrics.curvature 0 (W.piece b).target x) x) :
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
  refine turn_mass N H _ (h b) ha _ _ _ (ht b) (hv b) _ (fun x hx j =>
    ⟨(hp _ x hx.2 j).1, (hp _ x hx.2 j).2.2⟩) (fun x hx => hl _ x hx.2) hC ?_
  intro x hx j
  have hj : 1 ≤ (j : ℝ) + 2 := by linarith [(Nat.cast_nonneg (α := ℝ) j)]
  exact ⟨(hq b x hx j).1.trans (div_le_self ha.le hj), (hq b x hx j).2.trans (div_le_self hC hj)⟩


end Boundary
end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
