import Papers.WP.Proof.Analysis.Painleve.Borel.NativeLaplaceGluing
import Papers.WP.Proof.Analysis.Painleve.NativeCoordinate

noncomputable section
namespace WP.Analysis.PainleveBorel
open Set Complex

/-- The actual same-side rays in the closed right half-plane. Their genuine
Laplace convergence domains remain on the principal coordinate branch. -/
abbrev PrincipalLaplaceRay (σ : ℝ) := {u : SignedLaplaceRay σ // 0≤u.val.re}

def principalLaplaceDomain (σ : ℝ) : Set ℂ :=
  ⋃ u : PrincipalLaplaceRay σ, nativeLaplaceDomain u.val.val

lemma principalLaplaceDomain_subset (σ : ℝ) :
    principalLaplaceDomain σ⊆nativeLaplaceUnion σ := by
  rintro x ⟨_,⟨u,rfl⟩,hx⟩
  exact ⟨u.val,hx⟩

lemma principalLaplaceDomain_open (σ : ℝ) : IsOpen (principalLaplaceDomain σ) :=
  isOpen_iUnion fun u => nativeLaplaceDomain_open u.val.val

lemma principalLaplaceDomain_preconnected {σ : ℝ} (hσ : |σ|=1) :
    IsPreconnected (principalLaplaceDomain σ) := by
  apply IsPreconnected.iUnion_of_reflTransGen
    (fun u : PrincipalLaplaceRay σ => (nativeLaplaceDomain_convex u.val.val).isPreconnected)
  intro u v
  apply Relation.ReflTransGen.single
  let m := min (σ*u.val.val.im) (σ*v.val.val.im)
  have hm : 0 < m := lt_min u.val.property.2 v.val.property.2
  obtain ⟨x,hxu,hxv⟩ := exists_common_far_laplace_point hm (min_le_left _ _) (min_le_right _ _)
  exact ⟨x,nativeLaplace_domain_of_cone hσ hm (min_le_left _ _) hxu,
    nativeLaplace_domain_of_cone hσ hm (min_le_right _ _) hxv⟩

lemma principalLaplaceDomain_nonempty {σ : ℝ} (hσ : |σ|=1) :
    (principalLaplaceDomain σ).Nonempty := by
  have hsquare : σ*σ=1 := by nlinarith [sq_abs σ]
  let u : SignedLaplaceRay σ := ⟨(σ:ℂ)*Complex.I, by
    constructor
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hσ, Complex.norm_I, mul_one]
    · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_im,
        Complex.I_re, mul_one, mul_zero, add_zero]
      rw [hsquare]
      norm_num⟩
  have hu : 0≤u.val.re := by simp [u, Complex.mul_re]
  refine ⟨-(10:ℂ)*(σ:ℂ)*Complex.I, mem_iUnion.mpr ⟨⟨u,hu⟩,?_⟩⟩
  change rayVolterraWeight (2/|((σ:ℂ)*Complex.I).im|)<
    ((-(10:ℂ)*(σ:ℂ)*Complex.I)*((σ:ℂ)*Complex.I)).re
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im]
  norm_num [rayVolterraWeight, hσ]
  nlinarith

lemma principalLaplaceDomain_slit {σ : ℝ} {x : ℂ}
    (hx : x∈principalLaplaceDomain σ) : x∈Complex.slitPlane := by
  obtain ⟨u,hu⟩ := mem_iUnion.mp hx
  rw [Complex.mem_slitPlane_iff]
  by_cases him : x.im=0
  · left
    change rayVolterraWeight (2/|u.val.val.im|)<(x*u.val.val).re at hu
    have hw : 0<rayVolterraWeight (2/|u.val.val.im|) := by
      unfold rayVolterraWeight
      positivity
    rw [Complex.mul_re,him,zero_mul,sub_zero] at hu
    by_contra! hn
    have hle := mul_nonpos_of_nonpos_of_nonneg hn u.property
    linarith
  · exact Or.inr him

lemma principalLaplaceDomain_coordinate_slit {σ : ℝ} {x : ℂ}
    (hx : x∈principalLaplaceDomain σ) :
    x/(PainleveNativeActual.action:ℂ)∈Complex.slitPlane := by
  have hs := principalLaplaceDomain_slit hx
  rcases Complex.mem_slitPlane_iff.mp hs with hr | hi
  · left
    simpa using div_pos hr PainleveNativeActual.action_pos
  · right
    simpa using div_ne_zero hi PainleveNativeActual.action_pos.ne'

end WP.Analysis.PainleveBorel
