import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPRationalRemovable

/-! A compactly supported point motion that is an exact translation on the inner disc. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter Metric IsManifold
open scoped Topology Manifold ContDiff UpperHalfPlane MatrixGroups
namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
namespace Physical.Holonomy.Goldman.Periods.Filling
namespace Developing

open Function
open scoped NNReal

theorem plateau (a b : ℂ) (r : ℝ) (hr : 0 < r)
    (hab : dist b a < r) :
    ∃ e : ℂ ≃ₜ ℂ, (∀ z ∈ ball a r, e z = z + (b - a)) ∧ EqOn e id (ball a (2*r))ᶜ := by
  let v : ℂ := r⁻¹ • (b - a)
  let k : ℝ≥0 := ⟨‖v‖, norm_nonneg _⟩
  let η (x : ℂ) := min r (max 0 (2*r - dist x a))
  let g (x : ℂ) := η x • v
  let f (x : ℂ) := x + g x
  have hDistance : LipschitzWith 1 (fun x : ℂ => 2*r - dist x a) := by
    apply LipschitzWith.mk_one
    intro x y
    rw [Real.dist_eq, show (2*r - dist x a) - (2*r - dist y a) = dist y a - dist x a by linarith,
      abs_sub_comm, ← Real.dist_eq]
    simpa only [NNReal.coe_one, one_mul] using (LipschitzWith.dist_left a).dist_le_mul x y
  have hη : LipschitzWith 1 η := (hDistance.const_max 0).const_min r
  have hg : LipschitzWith k g := LipschitzWith.of_dist_le_mul fun x y => by
    calc
      dist (g x) (g y) = dist (η x) (η y) * ‖v‖ := by
        dsimp only [g]
        rw [dist_eq_norm, ← sub_smul, norm_smul, Real.dist_eq, Real.norm_eq_abs]
      _ ≤ dist x y * ‖v‖ := mul_le_mul_of_nonneg_right
        (by simpa only [NNReal.coe_one, one_mul] using hη.dist_le_mul x y) (norm_nonneg _)
      _ = k * dist x y := mul_comm _ _
  have hk : k < 1 := by
    change ‖r⁻¹ • (b - a)‖ < 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), ← dist_eq_norm]
    rw [← div_eq_inv_mul, div_lt_one hr]
    exact hab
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
  refine ⟨e, ?_, ?_⟩
  · intro z hz
    have h : r ≤ 2*r - dist z a := by linarith [mem_ball.mp hz]
    change z + min r (max 0 (2*r - dist z a)) • (r⁻¹ • (b - a)) = _
    rw [min_eq_left (h.trans (le_max_right _ _)), smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  · intro z hz
    have hz' : 2*r ≤ dist z a := le_of_not_gt hz
    change z + min r (max 0 (2*r - dist z a)) • v = z
    rw [max_eq_left (sub_nonpos.mpr hz'), min_eq_right hr.le, zero_smul, add_zero]

end Developing
end Physical.Holonomy.Goldman.Periods.Filling
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
