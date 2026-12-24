import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalRegular

/-! Direct shadows are intervals even before classifying transported walls. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.Geometry.HyperbolicGaps.Normal

open Filter Set MeasureTheory Metric
open scoped UpperHalfPlane MatrixGroups _root_.Topology
open WP.V5.Stage1.FermiCollar
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicCollar
open WP.Geometry.HyperbolicModel.ConvexDomain
variable {G : Subgroup SL(2, ℝ)} {U : Set ℍ} (hG : Invariant G U)
    (o : ℍ) (ho : o ∈ interior U) (i : BoundaryWall U)

private theorem positive_coeff (A : SL(2, ℝ)) (h : ∀ t, 0 < (A • axis t).re) :
    0 ≤ A 0 0 * A 1 0 := by
  have hd : Disjoint (range axis) (range (conjugateAxis A)) := by
    apply Set.disjoint_left.mpr
    rintro z hz ⟨t, rfl⟩
    exact (h t).ne' ((mem_range_axis_iff _).mp hz)
  have hp := coefficient_product_nonneg_of_disjoint_axes A hd
  have hq := div_pos (h 0) (A • axis 0).im_pos
  rw [smul_axis_re_div_im, Real.exp_zero, mul_one, div_one] at hq
  by_contra! hh
  have h₀ : 0 < A 0 1 * A 1 1 := by linarith
  exact hp.not_gt (mul_neg_of_neg_of_pos hh h₀)

private theorem convex_poly (A : SL(2, ℝ)) (h : 0 ≤ A 0 0 * A 1 0) :
    IsPreconnected {s : ℝ | polynomial A (Real.exp s) < 0} := by
  refine Set.OrdConnected.isPreconnected ⟨?_⟩
  intro x hx y hy z hz
  change polynomial A (Real.exp x) < 0 at hx
  change polynomial A (Real.exp y) < 0 at hy
  change polynomial A (Real.exp z) < 0
  rcases hz.1.eq_or_lt with h₀|h₀
  · exact h₀ ▸ hx
  rcases hz.2.eq_or_lt with h₁|h₁
  · exact h₁.symm ▸ hy
  have h₂ := sub_pos.mpr (Real.exp_lt_exp.mpr h₀)
  have h₃ := sub_pos.mpr (Real.exp_lt_exp.mpr h₁)
  have h₄ := sub_pos.mpr (Real.exp_lt_exp.mpr (h₀.trans h₁))
  apply lt_of_mul_lt_mul_right _ h₄.le
  rw [zero_mul]
  have h₅ := add_neg (mul_neg_of_neg_of_pos hx h₃) (mul_neg_of_neg_of_pos hy h₂)
  have h₆ := mul_nonneg (mul_nonneg (mul_nonneg h h₂.le) h₃.le) h₄.le
  unfold polynomial at *
  linarith only [h₅, h₆]

theorem shadow_interval (hc : IsClosed U) (hv : GeodesicallyConvex U)
    (hb : LocallyGeodesicBoundary U) (j : BoundaryWall U) (hne : i ≠ j) :
    IsPreconnected (shadow o ho i j) := by
  apply convex_poly
  apply positive_coeff
  intro t
  have h := path_starts o ho i j hc hv hb hne t
  have he : fermiPoint 0 t = axis t := by
    apply UpperHalfPlane.ext_re_im <;> simp [fermiPoint, axis]
  rwa [he] at h

theorem shadow_self : shadow o ho i i = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro s h
  obtain ⟨v, hv, h'⟩ := ((eventually_gt_atTop (0 : ℝ)).and (shadow_end o ho i i h)).exists
  change ((wallFrame U o ho i)⁻¹ • (wallFrame U o ho i • fermiPoint v s)).re < 0 at h'
  rw [inv_smul_smul] at h'
  have hn : 0 < (fermiPoint v s).re :=
    div_pos (mul_pos (Real.exp_pos _) (Real.sinh_pos_iff.mpr hv)) (Real.cosh_pos v)
  exact h'.not_ge hn.le

end WP.Geometry.HyperbolicGaps.Normal
