import Papers.WP.Proof.Analysis.Painleve.Borel.LaplaceClosingSegment
import Papers.WP.Proof.Analysis.Painleve.Borel.ActualLaplaceODE

/-! True deformation of the actual off-ray Laplace integral, using a primitive
on a genuine slit cone and a direction-uniform vanishing closing segment. -/
noncomputable section
namespace WP.Analysis.PainleveBorel
open Set Filter MeasureTheory
open scoped Topology

lemma signed_direction_abs_im_lower {u : ℂ} {σ m : ℝ} (hσ : |σ|=1)
    (hu : m≤σ*u.im) : m≤|u.im| := by
  apply hu.trans
  simpa only [abs_mul, hσ, one_mul] using le_abs_self (σ*u.im)

lemma rayVolterraWeight_le_cone {u : ℂ} {m : ℝ} (hm : 0 < m) (hu : m≤|u.im|) :
    rayVolterraWeight (2/|u.im|)≤8/m+1 := by
  have hh := div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤8) hm hu
  unfold rayVolterraWeight
  convert add_le_add_right hh 1 using 1 <;> ring

lemma nativeLaplace_domain_of_cone {u x : ℂ} {σ m : ℝ} (hσ : |σ|=1) (hm : 0 < m)
    (hu : m≤σ*u.im) (hx : 8/m+1<(x*u).re) : x∈nativeLaplaceDomain u :=
  lt_of_le_of_lt (rayVolterraWeight_le_cone hm (signed_direction_abs_im_lower hσ hu)) hx

lemma nativeLaplace_truncated_tendsto {u : ℂ} (hu : ‖u‖=1) (him : u.im≠0)
    {x : ℂ} (hx : x∈nativeLaplaceDomain u) :
    Tendsto (fun R : ℝ => complexSegmentIntegral (nativeBorelLaplaceKernel x) 0 ((R:ℂ)*u))
      atTop (𝓝 (nativeLaplace u x)) := by
  have he := intervalIntegral_tendsto_integral_Ioi (a := 0)
    (nativeLaplaceMoment_integrable 0 hu him hx) tendsto_id
  simpa only [complexSegmentIntegral_zero_ray, nativeBorelLaplaceKernel,
    nativeLaplace, nativeLaplaceMoment, nativeLaplaceIntegrand, pow_zero, one_mul, id_eq] using he

lemma nativeLaplace_truncated_triangle {u v : ℂ} (hu : ‖u‖=1) (hv : ‖v‖=1)
    {σ m : ℝ} (hm : 0 < m) (hdu : m≤σ*u.im) (hdv : m≤σ*v.im)
    (x : ℂ) (R : ℝ) (hR : 0≤R) :
    complexSegmentIntegral (nativeBorelLaplaceKernel x) 0 ((R:ℂ)*u)+
      complexSegmentIntegral (nativeBorelLaplaceKernel x) ((R:ℂ)*u) ((R:ℂ)*v)=
      complexSegmentIntegral (nativeBorelLaplaceKernel x) 0 ((R:ℂ)*v) := by
  exact complexSegmentIntegral_triangle (signedSlitCone_convex σ hm.le) (signedSlitCone_open σ m)
    (nativeBorelLaplaceKernel_cone_analytic x σ hm) (signedSlitCone_zero_mem σ hm)
    (signedSlitCone_ray_mem hu hm hdu R hR) (signedSlitCone_ray_mem hv hm hdv R hR)

/-- Equality of actual Laplace integrals on a concrete nonempty common
convergence region; no target equation or ray-independence axiom is an input. -/
theorem nativeLaplace_ray_rotation_far {u v : ℂ} (hu : ‖u‖=1) (hv : ‖v‖=1)
    {σ m : ℝ} (hσ : |σ|=1) (hm : 0 < m) (hdu : m≤σ*u.im) (hdv : m≤σ*v.im)
    {x : ℂ} (hxu : 8/m+1<(x*u).re) (hxv : 8/m+1<(x*v).re) :
    nativeLaplace u x=nativeLaplace v x := by
  have hui : u.im≠0 := abs_pos.mp (hm.trans_le (signed_direction_abs_im_lower hσ hdu))
  have hvi : v.im≠0 := abs_pos.mp (hm.trans_le (signed_direction_abs_im_lower hσ hdv))
  have htu := nativeLaplace_truncated_tendsto hu hui (nativeLaplace_domain_of_cone hσ hm hdu hxu)
  have htv := nativeLaplace_truncated_tendsto hv hvi (nativeLaplace_domain_of_cone hσ hm hdv hxv)
  have htc := nativeLaplace_closing_tendsto_zero hu hv hσ hm hdu hdv hxu hxv
  have he : (fun R : ℝ => complexSegmentIntegral (nativeBorelLaplaceKernel x) 0 ((R:ℂ)*v))=ᶠ[atTop]
      (fun R : ℝ => complexSegmentIntegral (nativeBorelLaplaceKernel x) 0 ((R:ℂ)*u)+
        complexSegmentIntegral (nativeBorelLaplaceKernel x) ((R:ℂ)*u) ((R:ℂ)*v)) := by
    filter_upwards [eventually_ge_atTop (0:ℝ)] with R hR
    exact (nativeLaplace_truncated_triangle hu hv hm hdu hdv x R hR).symm
  simpa only [add_zero] using tendsto_nhds_unique (htu.add htc) (htv.congr' he)

end WP.Analysis.PainleveBorel
