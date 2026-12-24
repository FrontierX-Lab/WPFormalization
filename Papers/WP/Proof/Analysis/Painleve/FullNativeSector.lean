import Papers.WP.Proof.Analysis.Painleve.FullLaplaceDomain
import Papers.WP.Proof.Analysis.Painleve.Borel.LaplaceSectorAngles
import Papers.WP.Proof.Analysis.Painleve.Borel.LaplaceUniformConeDecay

noncomputable section
namespace WP.Analysis.PainleveBorel
open Set Complex
open WP.External.PainleveAnalytic

/-- Three actual upper Borel rays uniformly cover every closed subsector of
the full native angle interval (-3π/2,π/2). This is the wide interval required
by the original GIKM sector after the exact 4/5 coordinate change. -/
theorem full_native_sector_decay (ε : ℝ) (hε : 0<ε) (_hεpi : ε<Real.pi) :
    ∃C R : ℝ,0<C ∧ 0<R ∧ ∀t θ : ℝ,R≤t→
      -3*Real.pi/2+ε≤θ→θ≤Real.pi/2-ε→
      ray θ t∈nativeLaplaceUnion 1 ∧
        ‖gluedNativeLaplace 1 (ray θ t)‖≤C*Real.rpow t (-4) := by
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
  obtain ⟨Cu,Ru,hCu,hRu,hu⟩ := nativeLaplace_uniform_cone_decay u.property.1
    (signedLaplaceRay_im_ne_zero u) hs
  obtain ⟨Cv,Rv,hCv,hRv,hv⟩ := nativeLaplace_uniform_cone_decay v.property.1
    (signedLaplaceRay_im_ne_zero v) hs
  obtain ⟨Cw,Rw,hCw,hRw,hw⟩ := nativeLaplace_uniform_cone_decay w.property.1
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
      (he : ‖nativeLaplace r.val (ray θ t)‖≤c*Real.rpow t (-4))
      (hc : c≤ max Cu (max Cv Cw)) :
      ray θ t∈nativeLaplaceUnion 1 ∧
        ‖gluedNativeLaplace 1 (ray θ t)‖≤ max Cu (max Cv Cw)*Real.rpow t (-4) := by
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
