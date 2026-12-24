import Papers.WP.Proof.Analysis.Painleve.Borel.RefinedVolterraAnalytic
import Papers.WP.Proof.Analysis.Painleve.Borel.BorelRayGeometry

noncomputable section
namespace WP.Analysis.PainleveBorel
open Set
open WP.External.PainleveAnalytic

lemma slitBorelH_unitRay_exp_bound {u : ℂ} (hunit : ‖u‖=1) (him : u.im≠0)
    (t : ℝ) (ht : 0≤t) :
    ‖slitBorelH ((t:ℂ)*u)‖≤rayVolterraRadius (2/|u.im|)*
      Real.exp (rayVolterraWeight (2/|u.im|)*t) := by
  obtain ⟨K,hK,hcv,h0,hp,hsub⟩ := exists_compact_convex_ray_patch him t
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hB : 0<2/|u.im| := div_pos (by norm_num) (abs_pos.mpr him)
  have he := slitBorelH_bound_on_compact_convex hcv h0
    (hsub.trans (borelRayStrip_subset_borelSlit him)) (2/|u.im|) hB
    (fun z => borelRayStrip_inverse_bound hunit him (hsub z.property)) hp
  simpa only [norm_mul, Complex.norm_of_nonneg ht, hunit, mul_one] using he

lemma slitBorelH_unitRay_continuous {u : ℂ} (him : u.im≠0) :
    Continuous (fun t : ℝ => slitBorelH ((t:ℂ)*u)) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  have hp := borelRayStrip_subset_borelSlit him (borelRayStrip_ray_mem him t)
  have ht : ContinuousAt (fun s : ℝ => (s:ℂ)*u) t := by fun_prop
  exact ContinuousAt.comp (f := fun s : ℝ => (s:ℂ)*u) (x := t)
    (slitBorelH_analytic _ hp).continuousAt ht

end WP.Analysis.PainleveBorel
