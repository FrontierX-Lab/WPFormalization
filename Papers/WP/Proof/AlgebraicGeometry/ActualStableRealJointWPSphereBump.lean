import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPDevelopingPlateau
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPRationalModuli

/-! A compactly supported smooth displacement fixing the other finite reference labels. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric
open scoped Manifold ContDiff Topology
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale ComplexEtale.Forget ComplexEtale.Forget.Fibre
local notation "G₀" => Spec (CommRingCat.of ℂ)

namespace Surface

open scoped NNReal
open Function
namespace Sphere

theorem bump_shift {a : ℂ} (χ : ContDiffBump a) :
    ∀ᶠ t : ℂ in 𝓝 0, ∃ e : ℂ ≃ₜ ℂ, ∀ z, e z = z + χ z • t := by
  obtain ⟨C, hC⟩ := ContDiff.lipschitzWith_of_hasCompactSupport χ.hasCompactSupport
    (χ.contDiff (n := 1)) (by simp)
  have hc : Continuous (fun t : ℂ => (C : ℝ) * ‖t‖) := continuous_const.mul continuous_norm
  filter_upwards [hc.continuousAt.eventually
    (gt_mem_nhds (show (C : ℝ) * ‖(0 : ℂ)‖ < 1 by simp))] with t ht
  let k : ℝ≥0 := C * ‖t‖₊
  have hk : k < 1 := by exact_mod_cast ht
  let g := fun z => χ z • t
  let f := fun z => z + g z
  have hg : LipschitzWith k g := LipschitzWith.of_dist_le_mul fun x y => by
    change dist (χ x • t) (χ y • t) ≤ (C : ℝ) * ‖t‖ * dist x y
    rw [dist_eq_norm, ← sub_smul, norm_smul, ← dist_eq_norm, mul_right_comm]
    exact mul_le_mul_of_nonneg_right (hC.dist_le_mul x y) (norm_nonneg _)
  have hδ : 0 < 1 - (k : ℝ) := sub_pos.mpr (by exact_mod_cast hk)
  have hAnti : AntilipschitzWith (((1 - (k : ℝ))⁻¹).toNNReal) f :=
    AntilipschitzWith.of_le_mul_dist fun x y => by
      have he : x - y = (f x - f y) + (g y - g x) := by dsimp [f]; abel
      have ht : dist x y ≤ dist (f x) (f y) + dist (g x) (g y) := by
        rw [dist_eq_norm, he, dist_eq_norm, dist_comm (g x), dist_eq_norm]
        exact norm_add_le _ _
      have hb := hg.dist_le_mul x y
      rw [Real.coe_toNNReal _ (inv_nonneg.mpr hδ.le), ← div_eq_inv_mul]
      apply (le_div_iff₀ hδ).mpr
      linarith
  have hSurj : Surjective f := by
    intro y
    let T (x : ℂ) := y - g x
    have hT : ContractingWith k T := ⟨hk, LipschitzWith.of_dist_le_mul fun x z => by
      have he : T x - T z = g z - g x := by dsimp [T]; abel
      simpa only [dist_eq_norm, he, norm_sub_rev (g z) (g x)] using hg.dist_le_mul x z⟩
    let x := ContractingWith.fixedPoint T hT
    have hx : y - g x = x := hT.fixedPoint_isFixedPt
    exact ⟨x, (sub_eq_iff_eq_add.mp hx).symm⟩
  let e := (hAnti.isEmbedding (continuous_id.add hg.continuous)).toHomeomorphOfSurjective hSurj
  exact ⟨e, fun _ => rfl⟩

theorem fixed_bump (a : ℂ) (h0 : a ≠ 0) (h1 : a ≠ 1) :
    ∃ χ : ContDiffBump a, (∀ᶠ z in 𝓝 (0 : ℂ), χ z = 0) ∧
      (∀ᶠ z in 𝓝 (1 : ℂ), χ z = 0) ∧ ∀ᶠ z in 𝓝 a, χ z = 1 := by
  let R := min (dist 0 a) (dist 1 a)
  have hr : 0 < R := lt_min (dist_pos.mpr h0.symm) (dist_pos.mpr h1.symm)
  let χ : ContDiffBump a := ⟨R / 2 / 2, R / 2, half_pos (half_pos hr), half_lt_self (half_pos hr)⟩
  have hu (x : ℂ) (hx : R ≤ dist x a) : ∀ᶠ z in 𝓝 x, χ z = 0 := by
    have h : χ.rOut < dist x a := lt_of_lt_of_le (half_lt_self hr) hx
    filter_upwards [(continuous_id.dist (continuous_const (y := a))).continuousAt.eventually
      (lt_mem_nhds h)] with z hz
    exact χ.zero_of_le_dist (le_of_lt hz)
  refine ⟨χ, hu 0 (min_le_left _ _), hu 1 (min_le_right _ _), ?_⟩
  filter_upwards [closedBall_mem_nhds a χ.rIn_pos] with z hz
  exact χ.one_of_mem_closedBall hz

end Sphere

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
