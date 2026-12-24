import Papers.WP.Proof.Analysis.Painleve.Borel.NativeLaplaceGluing
import Papers.WP.Proof.Analysis.Painleve.RotatedNativeCoordinate

noncomputable section
namespace WP.Analysis.PainleveBorel
open Set Complex

/-- The full same-side family, including rays in the left half-plane, has
one connected genuine Laplace convergence domain. -/
theorem nativeLaplaceUnion_preconnected {σ : ℝ} (hσ : |σ|=1) :
    IsPreconnected (nativeLaplaceUnion σ) := by
  have he : nativeLaplaceUnion σ=⋃u : SignedLaplaceRay σ,nativeLaplaceDomain u.val := by
    ext x
    simp [nativeLaplaceUnion]
  rw [he]
  apply IsPreconnected.iUnion_of_reflTransGen
    (fun u : SignedLaplaceRay σ => (nativeLaplaceDomain_convex u.val).isPreconnected)
  intro u v
  apply Relation.ReflTransGen.single
  let m := min (σ*u.val.im) (σ*v.val.im)
  have hm : 0 < m := lt_min u.property.2 v.property.2
  obtain ⟨x,hxu,hxv⟩ := exists_common_far_laplace_point hm (min_le_left _ _) (min_le_right _ _)
  exact ⟨x,nativeLaplace_domain_of_cone hσ hm (min_le_left _ _) hxu,
    nativeLaplace_domain_of_cone hσ hm (min_le_right _ _) hxv⟩

/-- For upper Borel integration rays, the full actual x-domain avoids the
positive imaginary axis, exactly the cut for angles (-3π/2,π/2). -/
theorem nativeLaplaceUnion_upper_rotated_slit {x : ℂ} (hx : x∈nativeLaplaceUnion 1) :
    Complex.I*x/(PainleveRotatedNative.action:ℂ)∈Complex.slitPlane := by
  obtain ⟨u,hu⟩ := hx
  have hui : 0<u.val.im := by simpa using u.property.2
  have hw : 0<rayVolterraWeight (2/|u.val.im|) := by unfold rayVolterraWeight; positivity
  change rayVolterraWeight (2/|u.val.im|)<(x*u.val).re at hu
  rw [Complex.mem_slitPlane_iff,Complex.div_ofReal_re,Complex.div_ofReal_im]
  by_cases hxre : x.re=0
  · left
    have hxim : x.im<0 := by
      rw [Complex.mul_re,hxre,zero_mul,zero_sub] at hu
      by_contra! hn
      have hh := mul_nonneg hn hui.le
      linarith
    simpa [Complex.mul_re] using div_pos (neg_pos.mpr hxim) PainleveRotatedNative.action_pos
  · right
    simpa [Complex.mul_im] using div_ne_zero hxre PainleveRotatedNative.action_pos.ne'

noncomputable def quarterBranch : ℂ := Complex.I*((Real.pi/2:ℝ):ℂ)

lemma exp_quarterBranch : Complex.exp quarterBranch=Complex.I := by
  convert Complex.exp_pi_div_two_mul_I using 1
  congr 1
  unfold quarterBranch
  push_cast
  ring

lemma nativeLaplaceUnion_quarterBranch_slit {x : ℂ} (hx : x∈nativeLaplaceUnion 1) :
    Complex.exp quarterBranch*x/(PainleveRotatedNative.action:ℂ)∈Complex.slitPlane := by
  rw [exp_quarterBranch]
  exact nativeLaplaceUnion_upper_rotated_slit hx

end WP.Analysis.PainleveBorel
