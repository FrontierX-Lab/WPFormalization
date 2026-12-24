import Papers.WP.Proof.Analysis.Painleve.PrincipalNativeCoverage

noncomputable section
namespace WP.Analysis.PainleveBorel
open Set Complex
open WP.External.PainleveAnalytic

lemma signed_small_phase_re_pos {σ δ : ℝ} (hσ : |σ|=1)
    (hδ : 0<δ) (hδpi : δ<Real.pi/2) :
    0<(Complex.exp (Complex.I*((σ*δ:ℝ):ℂ))).re := by
  have hc := Real.cos_pos_of_mem_Ioo (show δ∈Ioo (-(Real.pi/2)) (Real.pi/2) from
    ⟨by linarith [Real.pi_pos],hδpi⟩)
  rcases (abs_eq (by norm_num : (0:ℝ)≤1)).mp hσ with h | h
  · simpa [h,Complex.exp_re,Complex.mul_re,Complex.mul_im] using hc
  · simpa [h,Complex.exp_re,Complex.mul_re,Complex.mul_im] using hc

/-- Every closed right sector eventually lies in the genuine connected
principal-branch Laplace domain, uniformly in its full angle range. -/
theorem right_sector_subset_principalLaplaceDomain {σ : ℝ} (hσ : |σ|=1)
    (ε : ℝ) (hε : 0<ε) (hεpi : ε<Real.pi/2) :
    ∃R : ℝ,0<R ∧ ∀t φ : ℝ,R≤t → |φ|≤Real.pi/2-ε →
      ray φ t∈principalLaplaceDomain σ := by
  have hδ : 0<ε/2 := half_pos hε
  have hδpi : ε/2<Real.pi := by linarith [Real.pi_pos]
  let u : SignedLaplaceRay σ := ⟨Complex.exp (Complex.I*((σ*(ε/2):ℝ):ℂ)),
    complexPhase_norm _,signed_small_phase_positive hσ hδ hδpi⟩
  have hre : 0≤u.val.re := (signed_small_phase_re_pos hσ hδ (by linarith)).le
  have hc : 0<Real.sin (ε/2) := Real.sin_pos_of_pos_of_lt_pi hδ hδpi
  obtain ⟨_C,R,_hC,hR,hb⟩ := nativeLaplace_uniform_cone_decay u.property.1
    (signedLaplaceRay_im_ne_zero u) hc
  refine ⟨R,hR,?_⟩
  intro t φ ht hφ
  have htre : Real.sin (ε/2)*t≤(ray φ t*u.val).re := by
    simpa only [mul_comm,u] using ray_small_phase_product_re_lower hσ hε hφ (hR.le.trans ht)
  exact mem_iUnion.mpr ⟨⟨u,hre⟩,(hb t ht (ray φ t) htre).1⟩

lemma ray_mem_slit_of_angle {φ t : ℝ} (ht : 0<t)
    (hlo : -Real.pi<φ) (hhi : φ<Real.pi) : ray φ t∈Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_cases hφ : φ=0
  · left
    simpa [ray,hφ] using ht
  · right
    have hs : Real.sin φ≠0 := fun he => hφ ((Real.sin_eq_zero_iff_of_lt_of_lt hlo hhi).mp he)
    simpa [ray,Complex.mul_im,Complex.exp_im,Complex.mul_re] using mul_ne_zero ht.ne' hs

/-- Every point quantified by the original native sector is on the precise
principal logarithm branch, including the entire interior radial range. -/
theorem nativeDomain_coordinate_slit (s : Side) {ε R : ℝ} (hε : 0<ε)
    (hR : 0<R) {z : ℂ} (hz : z∈nativeDomain s ε R) :
    z/(PainleveNativeActual.action:ℂ)∈Complex.slitPlane := by
  obtain ⟨t,φ,ht,hlo,hhi,rfl⟩ := hz
  have hp : -Real.pi<φ ∧ φ<Real.pi := by
    cases s <;> simp only [sideSign,one_mul,neg_one_mul] at hlo hhi <;>
      constructor <;> linarith [Real.pi_pos]
  have hs := ray_mem_slit_of_angle (hR.trans ht) hp.1 hp.2
  rcases Complex.mem_slitPlane_iff.mp hs with hr | hi
  · left
    simpa using div_pos hr PainleveNativeActual.action_pos
  · right
    simpa using div_ne_zero hi PainleveNativeActual.action_pos.ne'

end WP.Analysis.PainleveBorel
