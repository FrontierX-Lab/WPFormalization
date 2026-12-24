import Papers.WP.Proof.Analysis.Painleve.FullLaplaceDomain
import Papers.WP.Proof.Analysis.Painleve.Borel.LaplaceSectorAngles
import Papers.WP.Proof.Analysis.Painleve.NativeLaplaceWatsonCone
import Papers.WP.Proof.Analysis.Painleve.FullNativeRealization

noncomputable section
namespace WP.Analysis.PainleveBorel
open Set Complex
open WP.External.PainleveAnalytic

/-- Every fixed Taylor order has a Watson estimate on every original closed
subsector of the full native angle interval (-3π/2,π/2), proved by the same
three actual integration rays, retaining their actual inverse-power polynomial. -/
theorem full_native_sector_watson (M : ℕ) (ε : ℝ) (hε : 0<ε) (_hεpi : ε<Real.pi) :
    ∃C R : ℝ,0<C ∧ 0<R ∧ ∀t θ : ℝ,R≤t→
      -3*Real.pi/2+ε≤θ→θ≤Real.pi/2-ε→
      ray θ t∈nativeLaplaceUnion 1 ∧
        ‖gluedNativeLaplace 1 (ray θ t) - nativeTaylorPolynomial M (ray θ t)‖≤C*Real.rpow t (-((M+1 : ℕ) : ℝ)) := by
  let δ := min (ε/2) (Real.pi/8)
  have hδ : 0<δ := lt_min (half_pos hε) (by positivity)
  have hdε : δ≤ε/2 := min_le_left _ _
  have hdπ : δ≤Real.pi/8 := min_le_right _ _
  have hδπ : δ<Real.pi := by linarith [Real.pi_pos]
  have hs : 0<Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ hδπ
  let u : SignedLaplaceRay 1 := ⟨Complex.exp (Complex.I*(δ:ℂ)),complexPhase_norm _,by
    simpa using signed_small_phase_positive (by norm_num : |(1:ℝ)|=1) hδ hδπ⟩
  let v : SignedLaplaceRay 1 := ⟨Complex.exp (Complex.I*((Real.pi/2:ℝ):ℂ)),complexPhase_norm _,by
    simpa using signed_small_phase_positive (by norm_num : |(1:ℝ)|=1)
      (by positivity : 0<Real.pi/2) (by linarith [Real.pi_pos] : Real.pi/2<Real.pi)⟩
  let w : SignedLaplaceRay 1 := ⟨Complex.exp (Complex.I*((Real.pi-δ:ℝ):ℂ)),complexPhase_norm _,by
    simpa using signed_small_phase_positive (by norm_num : |(1:ℝ)|=1)
      (by linarith : 0<Real.pi-δ) (by linarith : Real.pi-δ<Real.pi)⟩
  obtain ⟨Cu,Ru,hCu,hRu,hu⟩ := nativeLaplace_uniform_cone_watson M u.property.1
    (signedLaplaceRay_im_ne_zero u) hs
  obtain ⟨Cv,Rv,hCv,hRv,hv⟩ := nativeLaplace_uniform_cone_watson M v.property.1
    (signedLaplaceRay_im_ne_zero v) hs
  obtain ⟨Cw,Rw,hCw,hRw,hw⟩ := nativeLaplace_uniform_cone_watson M w.property.1
    (signedLaplaceRay_im_ne_zero w) hs
  refine ⟨max Cu (max Cv Cw),max Ru (max Rv Rw),lt_max_of_lt_left hCu,
    lt_max_of_lt_left hRu,?_⟩
  intro t θ ht hlo hhi
  have ht0 : 0<t := (lt_max_of_lt_left hRu).trans_le ht
  have htu : Ru≤t := (le_max_left _ _).trans ht
  have htv : Rv≤t := ((le_max_left _ _).trans (le_max_right _ _)).trans ht
  have htw : Rw≤t := ((le_max_right _ _).trans (le_max_right _ _)).trans ht
  have bound (r : SignedLaplaceRay 1) (c : ℝ)
      (hd : ray θ t∈nativeLaplaceDomain r.val)
      (he : ‖nativeLaplace r.val (ray θ t) - nativeTaylorPolynomial M (ray θ t)‖≤c*Real.rpow t (-((M+1 : ℕ) : ℝ)))
      (hc : c≤ max Cu (max Cv Cw)) :
      ray θ t∈nativeLaplaceUnion 1 ∧
        ‖gluedNativeLaplace 1 (ray θ t) - nativeTaylorPolynomial M (ray θ t)‖≤ max Cu (max Cv Cw)*Real.rpow t (-((M+1 : ℕ) : ℝ)) := by
    refine ⟨⟨r,hd⟩,?_⟩
    rw [gluedNativeLaplace_eq_on_ray (by norm_num : |(1:ℝ)|=1) r hd]
    exact he.trans (mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg ht0.le _))
  by_cases hleft : θ≤-3*Real.pi/4
  · have ha : |θ+(Real.pi-δ)|≤Real.pi/2-δ := by
      rw [abs_le]
      constructor <;> linarith [Real.pi_pos]
    have hre : Real.sin δ*t≤(ray θ t*w.val).re := by
      change Real.sin δ*t≤(ray θ t*Complex.exp (Complex.I*((Real.pi-δ:ℝ):ℂ))).re
      rw [ray_complexPhase_product_re]
      simpa [mul_comm] using mul_le_mul_of_nonneg_left (cos_ge_sin_of_margin hδ.le ha) ht0.le
    exact bound w Cw (hw t htw _ hre).1 (hw t htw _ hre).2
      ((le_max_right _ _).trans (le_max_right _ _))
  · by_cases hright : -Real.pi/4≤θ
    · have ha : |θ+δ|≤Real.pi/2-δ := by
        rw [abs_le]
        constructor <;> linarith [Real.pi_pos]
      have hre : Real.sin δ*t≤(ray θ t*u.val).re := by
        change Real.sin δ*t≤(ray θ t*Complex.exp (Complex.I*(δ:ℂ))).re
        rw [ray_complexPhase_product_re]
        simpa [mul_comm] using mul_le_mul_of_nonneg_left (cos_ge_sin_of_margin hδ.le ha) ht0.le
      exact bound u Cu (hu t htu _ hre).1 (hu t htu _ hre).2 (le_max_left _ _)
    · have ha : |θ+Real.pi/2|≤Real.pi/2-δ := by
        rw [abs_le]
        constructor <;> linarith [Real.pi_pos]
      have hre : Real.sin δ*t≤(ray θ t*v.val).re := by
        change Real.sin δ*t≤(ray θ t*Complex.exp (Complex.I*((Real.pi/2:ℝ):ℂ))).re
        rw [ray_complexPhase_product_re]
        simpa [mul_comm] using mul_le_mul_of_nonneg_left (cos_ge_sin_of_margin hδ.le ha) ht0.le
      exact bound v Cv (hv t htv _ hre).1 (hv t htv _ hre).2
        ((le_max_left _ _).trans (le_max_right _ _))

end WP.Analysis.PainleveBorel

namespace WP.Analysis.PainleveGIKMActual
open PainleveBorel
open WP.External.PainleveAnalytic

/-- The same estimate, reconstructed on the exact original actual PI
function, before the separate coefficient/table and polar-power identification. -/
theorem baseSolution_fixed_native_watson (M : ℕ) (ε : ℝ) (hε : 0 < ε) (hεpi : ε < Real.pi) :
    ∃ C R : ℝ, 0 < C ∧ 0 < R ∧ ∀ t θ : ℝ, R ≤ t →
      -3*Real.pi/2+ε ≤ θ → θ ≤ Real.pi/2-ε →
      ‖baseSolution (PainleveRotatedNative.coordinate quarterBranch (ray θ t)) -
        (nativeTaylorPolynomial M (ray θ t)+1-4/(25*(ray θ t)^2))*
          PainleveRotatedNative.fifthRoot quarterBranch (ray θ t)^2‖ ≤
        (C*Real.rpow t (-((M+1 : ℕ) : ℝ)))*
          ‖PainleveRotatedNative.fifthRoot quarterBranch (ray θ t)‖^2 := by
  obtain ⟨C,R,hC,hR,hw⟩ := full_native_sector_watson M ε hε hεpi
  refine ⟨C,R,hC,hR,?_⟩
  intro t θ ht hlo hhi
  obtain ⟨hd,hb⟩ := hw t θ ht hlo hhi
  rw [baseSolution_reconstruct hd]
  have he :
      (gluedNativeLaplace 1 (ray θ t)+1-4/(25*(ray θ t)^2))*
          PainleveRotatedNative.fifthRoot quarterBranch (ray θ t)^2 -
        (nativeTaylorPolynomial M (ray θ t)+1-4/(25*(ray θ t)^2))*
          PainleveRotatedNative.fifthRoot quarterBranch (ray θ t)^2 =
      (gluedNativeLaplace 1 (ray θ t)-nativeTaylorPolynomial M (ray θ t))*
        PainleveRotatedNative.fifthRoot quarterBranch (ray θ t)^2 := by ring
  rw [he,norm_mul,norm_pow]
  exact mul_le_mul_of_nonneg_right hb (sq_nonneg _)

end WP.Analysis.PainleveGIKMActual
