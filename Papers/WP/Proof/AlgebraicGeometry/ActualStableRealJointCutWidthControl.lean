import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutWidthLayer
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNCanonicalHeight

/-! A common invariant profile controls the width and its first derivatives in every active
  chart. -/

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

theorem controlled_taper {m : ℕ} (W : (domains hr).FiniteCover m) (H : Height hr)
    (R : Fin m → V → ℝ) (hp : ∀ i, ∀ x ∈ smoothPart hr (W.piece i), 0 ≤ R i x)
    (hR : ∀ i, ∀ x ∈ smoothPart hr (W.piece i), ∃ C, ∀ᶠ y in 𝓝 x,
      y ∈ smoothPart hr (W.piece i) → R i y ≤ C) :
    ∃ (f : ℝ → ℝ) (C : ℝ), 0 ≤ C ∧ ContDiff ℝ ∞ f ∧ (∀ t, 0 < f t ∧ f t ≤ 2) ∧
      ∀ i, ∀ x ∈ smoothPart hr (W.piece i),
        let v := f ∘ H.value (W.piece i).target
        v x * R i x ≤ 2 ∧ ‖fderiv ℝ v x‖ * R i x ≤ C := by
  let T := fun i => H.value (W.piece i).target
  let r := fun i x => (1 + ‖fderiv ℝ (T i) x‖) * R i x
  have hs (i) (x) (hx : x ∈ smoothPart hr (W.piece i)) : ContDiffAt ℝ ∞ (T i) x :=
    (H.smooth _).contDiffAt ((smooth_open hr _).mem_nhds hx.2)
  have hb (i) (x) (hx : x ∈ smoothPart hr (W.piece i)) :
      ∃ C, ∀ᶠ y in 𝓝 x, y ∈ smoothPart hr (W.piece i) → r i y ≤ C := by
    obtain ⟨C, hC⟩ := hR i x hx
    have hd := (hs i x hx).continuousAt_fderiv (by simp)
    refine ⟨(1 + (‖fderiv ℝ (T i) x‖ + 1)) * C, ?_⟩
    filter_upwards [hC, hd.norm.eventually (gt_mem_nhds (lt_add_one _))] with y hy hy' hy''
    exact mul_le_mul (add_le_add le_rfl hy'.le) (hy hy'') (hp i y hy'') (by positivity)
  choose b hb' ht using fun (i : Fin m) (k : ℕ) => layer_bound H (W.piece i) (r i) (hb i) (k + 1)
  let B := fun k => ∑ i, b i k
  obtain ⟨C, hC, hc⟩ := Gauge.transition_bound
  refine ⟨Width.taper B, 2 * C, by positivity, Width.smooth B, fun t =>
    ⟨Width.positive B t, ?_⟩, ?_⟩
  · simpa only [mul_one] using Width.bounded B t zero_le_one
      (fun _ _ => le_add_of_nonneg_right (abs_nonneg _))
  intro i x hx v
  have hq (k : ℕ) (hk : T i x ≤ k + 1) : r i x ≤ 1 + |B k| :=
    (ht i k x hx hk).trans ((Finset.single_le_sum (f := fun i => b i k)
      (fun j _ => hb' j k) (Finset.mem_univ i)).trans
      ((le_abs_self _).trans (le_add_of_nonneg_left zero_le_one)))
  have hp' := hp i x hx
  have h₁ : R i x ≤ r i x :=
    le_mul_of_one_le_left hp' (le_add_of_nonneg_right (norm_nonneg _))
  have h₂ : ‖fderiv ℝ (T i) x‖ * R i x ≤ r i x :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hp'
  refine ⟨Width.bounded B (T i x) hp' (fun k hk => h₁.trans (hq k hk)), ?_⟩
  change ‖fderiv ℝ (Width.taper B ∘ T i) x‖ * R i x ≤ _
  rw [fderiv_comp x ((Width.smooth B).differentiable (by simp) _)
    ((hs i x hx).differentiableAt (by simp))]
  refine (mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le _ _) hp').trans ?_
  rw [mul_assoc]
  exact Width.derivative B (T i x) (by positivity) hC hc fun k hk => h₂.trans (hq k hk)

end Boundary
end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
