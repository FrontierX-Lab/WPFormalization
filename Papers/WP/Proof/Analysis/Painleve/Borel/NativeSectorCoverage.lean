import Papers.WP.Proof.Analysis.Painleve.Borel.GluedLaplaceRightDecay

noncomputable section
namespace WP.Analysis.PainleveBorel
open Set
open WP.External.PainleveAnalytic
open scoped ComplexConjugate

lemma upperNativeDomain_subset_laplaceUnion (ε : ℝ) (hε : 0<ε) (hεpi : ε<Real.pi/4) :
    ∃ R : ℝ, 0<R ∧ nativeDomain .upper ε R⊆nativeLaplaceUnion (-1) := by
  have hδ : 0<ε/2 := half_pos hε
  have hδpi : ε/2<Real.pi := by linarith [Real.pi_pos]
  have hc : 0<Real.sin (ε/2) := Real.sin_pos_of_pos_of_lt_pi hδ hδpi
  let u : SignedLaplaceRay (-1) := ⟨Complex.exp (Complex.I*((-(ε/2):ℝ):ℂ)),
    complexPhase_norm _, by simpa only [neg_one_mul] using
      signed_small_phase_positive (by norm_num : |(-1:ℝ)|=1) hδ hδpi⟩
  let v : SignedLaplaceRay (-1) := ⟨-Complex.I, by simp⟩
  obtain ⟨C₁,R₁,_,hR₁,hu⟩ := nativeLaplace_uniform_cone_decay u.property.1 (signedLaplaceRay_im_ne_zero u) hc
  obtain ⟨C₂,R₂,_,hR₂,hv⟩ := nativeLaplace_uniform_cone_decay v.property.1 (signedLaplaceRay_im_ne_zero v) hc
  refine ⟨max R₁ R₂, lt_max_of_lt_left hR₁, ?_⟩
  rintro z ⟨t,φ,ht,hlo,hhi,rfl⟩
  simp only [sideSign, one_mul] at hlo hhi
  have ht0 : 0<t := (lt_max_of_lt_left hR₁).trans ht
  by_cases hφ : φ≤Real.pi/4
  · have harg : |φ-ε/2|≤Real.pi/2-ε/2 := by
      rw [abs_le]
      constructor <;> linarith [Real.pi_pos]
    have hcos := cos_ge_sin_of_margin hδ.le harg
    have hre : Real.sin (ε/2)*t≤(ray φ t*u.val).re := by
      change Real.sin (ε/2)*t≤(ray φ t*Complex.exp (Complex.I*((-(ε/2):ℝ):ℂ))).re
      rw [ray_complexPhase_product_re]
      simpa only [sub_eq_add_neg, mul_comm] using mul_le_mul_of_nonneg_left hcos ht0.le
    exact ⟨u,(hu t ((le_max_left _ _).trans ht.le) _ hre).1⟩
  · have harg : |φ-Real.pi/2|≤Real.pi/2-ε/2 := by
      rw [abs_le]
      constructor <;> linarith [Real.pi_pos]
    have hsin : Real.sin (ε/2)≤Real.sin φ := by
      simpa only [Real.cos_sub_pi_div_two] using cos_ge_sin_of_margin hδ.le harg
    have hre : Real.sin (ε/2)*t≤(ray φ t*v.val).re := by
      change Real.sin (ε/2)*t≤(ray φ t*(-Complex.I)).re
      have he : (ray φ t*(-Complex.I)).re=t*Real.sin φ := by
        simp [ray, Complex.mul_re, Complex.mul_im, Complex.exp_im]
      rw [he]
      simpa only [mul_comm] using mul_le_mul_of_nonneg_left hsin ht0.le
    exact ⟨v,(hv t ((le_max_right _ _).trans ht.le) _ hre).1⟩

lemma nativeLaplaceUnion_conj {σ : ℝ} {z : ℂ} (hz : z∈nativeLaplaceUnion σ) :
    conj z∈nativeLaplaceUnion (-σ) := by
  obtain ⟨u,hu⟩ := hz
  change rayVolterraWeight (2/|u.val.im|)<(z*u.val).re at hu
  let v : SignedLaplaceRay (-σ) := ⟨conj u.val, by
    constructor
    · simpa using u.property.1
    · simpa only [Complex.conj_im, neg_mul_neg] using u.property.2⟩
  refine ⟨v,?_⟩
  change rayVolterraWeight (2/|(conj u.val).im|)<(conj z*conj u.val).re
  simpa only [Complex.conj_im, abs_neg, ← map_mul, Complex.conj_re] using hu

lemma conj_ray (φ t : ℝ) : conj (ray φ t)=ray (-φ) t := by
  unfold ray
  rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul,
    Complex.conj_I, Complex.conj_ofReal]
  congr 2
  push_cast
  ring

lemma lowerNativeDomain_subset_laplaceUnion (ε : ℝ) (hε : 0<ε) (hεpi : ε<Real.pi/4) :
    ∃ R : ℝ, 0<R ∧ nativeDomain .lower ε R⊆nativeLaplaceUnion 1 := by
  obtain ⟨R,hR,hu⟩ := upperNativeDomain_subset_laplaceUnion ε hε hεpi
  refine ⟨R,hR,?_⟩
  rintro z ⟨t,φ,ht,hlo,hhi,rfl⟩
  have hm : conj (ray φ t)∈nativeDomain .upper ε R := by
    rw [conj_ray]
    refine ⟨t,-φ,ht,?_,?_,rfl⟩
    · simpa only [sideSign, one_mul, neg_one_mul] using hlo
    · simpa only [sideSign, one_mul, neg_one_mul] using hhi
  simpa only [neg_neg, Complex.conj_conj] using nativeLaplaceUnion_conj (hu hm)

/-- Inclusion uses the exact original quarter-extended native sector. -/
theorem nativeDomain_subset_laplaceUnion (s : Side) (ε : ℝ) (hε : 0<ε) (hεpi : ε<Real.pi/4) :
    ∃ R : ℝ, 0<R ∧ nativeDomain s ε R⊆nativeLaplaceUnion (-sideSign s) := by
  cases s
  · exact upperNativeDomain_subset_laplaceUnion ε hε hεpi
  · simpa only [sideSign, neg_neg] using lowerNativeDomain_subset_laplaceUnion ε hε hεpi

end WP.Analysis.PainleveBorel
