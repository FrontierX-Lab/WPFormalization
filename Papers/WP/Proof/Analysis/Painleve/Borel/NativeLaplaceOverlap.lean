import Papers.WP.Proof.Analysis.Painleve.Borel.NativeLaplaceRayRotation

noncomputable section
namespace WP.Analysis.PainleveBorel
open Set Filter
open scoped Topology

lemma nativeLaplaceDomain_convex (u : ℂ) : Convex ℝ (nativeLaplaceDomain u) := by
  have hl : IsLinearMap ℝ (fun x : ℂ => (x*u).re) := {
    map_add := by intro x y; simp only [add_mul, Complex.add_re]
    map_smul := by intro a z; simp only [smul_mul_assoc, Complex.smul_re, smul_eq_mul] }
  exact convex_halfSpace_gt hl _

lemma exists_common_far_laplace_point {u v : ℂ} {σ m : ℝ} (hm : 0 < m)
    (hu : m≤σ*u.im) (hv : m≤σ*v.im) :
    ∃ x : ℂ, 8/m+1<(x*u).re ∧ 8/m+1<(x*v).re := by
  let c : ℝ := (8/m+2)/m
  let x : ℂ := -(σ:ℂ)*Complex.I*(c:ℂ)
  have hc : 0<c := by dsimp [c]; positivity
  have hcm : c*m=8/m+2 := by dsimp [c]; rw [div_mul_cancel₀ _ hm.ne']
  have he (w : ℂ) : (x*w).re=c*(σ*w.im) := by
    simp only [x, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  refine ⟨x,?_,?_⟩
  · rw [he]
    have hh := mul_le_mul_of_nonneg_left hu hc.le
    rw [hcm] at hh
    linarith
  · rw [he]
    have hh := mul_le_mul_of_nonneg_left hv hc.le
    rw [hcm] at hh
    linarith

/-- Equality on the full intersection of the actual convergence half-planes,
obtained from the proved large-parameter contour deformation by identity. -/
theorem nativeLaplace_eqOn_overlap {u v : ℂ} (hu : ‖u‖=1) (hv : ‖v‖=1)
    {σ m : ℝ} (hσ : |σ|=1) (hm : 0 < m) (hdu : m≤σ*u.im) (hdv : m≤σ*v.im) :
    EqOn (nativeLaplace u) (nativeLaplace v) (nativeLaplaceDomain u∩nativeLaplaceDomain v) := by
  have hui : u.im≠0 := abs_pos.mp (hm.trans_le (signed_direction_abs_im_lower hσ hdu))
  have hvi : v.im≠0 := abs_pos.mp (hm.trans_le (signed_direction_abs_im_lower hσ hdv))
  obtain ⟨x,hxu,hxv⟩ := exists_common_far_laplace_point hm hdu hdv
  have he : nativeLaplace u=ᶠ[𝓝 x] nativeLaplace v := by
    have ho (w : ℂ) : IsOpen {z : ℂ | 8/m+1<(z*w).re} := by
      apply isOpen_lt continuous_const
      fun_prop
    filter_upwards [(ho u).mem_nhds hxu, (ho v).mem_nhds hxv] with y hyu hyv
    exact nativeLaplace_ray_rotation_far hu hv hσ hm hdu hdv hyu hyv
  exact ((nativeLaplace_analytic hu hui).mono inter_subset_left).eqOn_of_preconnected_of_eventuallyEq
    ((nativeLaplace_analytic hv hvi).mono inter_subset_right)
    ((nativeLaplaceDomain_convex u).inter (nativeLaplaceDomain_convex v)).isPreconnected
    ⟨nativeLaplace_domain_of_cone hσ hm hdu hxu, nativeLaplace_domain_of_cone hσ hm hdv hxv⟩ he

end WP.Analysis.PainleveBorel
