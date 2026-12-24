import Papers.WP.Proof.HigherOrder.V5GaussianSourceIntegrandIdentity

set_option maxHeartbeats 4800000
noncomputable section
namespace WP.HigherOrder.V5
open Set Filter MeasureTheory WP.Analysis
open WP.V5.Task2.HigherOrder.Remaining2 WP.V5.Task2.HigherOrder.Remaining3
open scoped Topology

lemma gaussian_actual_lattice_central_integral (p g k : ℕ) (hs : Stable g p) (hk : 1 ≤ k)
    (Ω U : Set ℂ) (L : ℕ → ℂ → ℂ) (S Bc Yc : ℂ → ℂ) (ν κ τ : ℝ)
    (hsource : OrdinaryMarkedSourceGerms p Ω U S Bc Yc)
    (D : GaussianOrdinaryData p Ω U S Bc Yc ν) (hτ : 0 < τ) (hτr : τ < D.radius)
    (hYseg : densityY (2*(k:ℝ)/(complexity g p:ℝ)) ∈ Ico (densityY ν) y₀) :
    let h : ℝ := complexity g p
    let Y := densityY (2*(k:ℝ)/h)
    let x := XR Y
    let σ := Real.sqrt (h*euler Psi x)
    ((x:ℂ)⁻¹^k/(2*(Real.pi:ℂ)*(σ:ℂ))*
      ∫ t : ℝ in -(τ*Real.sqrt h)..τ*Real.sqrt h,
        Complex.exp (-Complex.I*(k:ℂ)*(t:ℂ)/(σ:ℂ))*
          sourceFiniteModel g p L S Bc Yc κ ((x:ℂ)*Complex.exp (Complex.I*(t:ℂ)/(σ:ℂ))))/
      (markedModel g p Y/Real.pi*x⁻¹^k/σ:ℂ)=premorseIntegral L D h τ ⌊κ*h⌋₊ Y := by
  dsimp only
  let h : ℝ := complexity g p
  let Y : ℝ := densityY (2*(k:ℝ)/h)
  let x : ℝ := XR Y
  let σ : ℝ := Real.sqrt (h*euler Psi x)
  let A : ℂ := (markedModel g p Y/Real.pi:ℂ)
  let f : ℝ → ℂ := fun t => Complex.exp (-Complex.I*(k:ℂ)*(t:ℂ)/(σ:ℂ))*
    sourceFiniteModel g p L S Bc Yc κ ((x:ℂ)*Complex.exp (Complex.I*(t:ℂ)/(σ:ℂ)))
  let G : ℝ → ℂ := fun u => gaussianFiniteSourceIntegrand L D h ⌊κ*h⌋₊ Y u
  have hh : 0 < h := by
    have hn : 0 < complexity g p := by dsimp [Stable,complexity] at *; omega
    change (0:ℝ) < (complexity g p:ℝ)
    exact_mod_cast hn
  have hk0 : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hDensity := physicalDensitySaddle_spec ((k:ℝ)/h) (div_pos hk0 hh)
  rw [show 2*((k:ℝ)/h)=2*(k:ℝ)/h by ring] at hDensity
  have hx : x ∈ Ioo (0:ℝ) xCritical := hDensity.1
  have hroot : (k:ℝ)=h*Psi x := by
    have he := (div_eq_iff hh.ne').mp hDensity.2.symm
    change (k:ℝ)=Psi x*h at he
    exact he.trans (mul_comm _ _)
  have hY : Y ∈ Ico (0:ℝ) y₀ := (densityY_spec _ (by positivity : 0 ≤ 2*(k:ℝ)/h)).1
  have hv : 0 < euler Psi x := mul_pos hx.1 (Psi_deriv_pos_interior x ⟨hx.1.le,hx.2⟩)
  have hrh : Real.sqrt h ≠ 0 := (Real.sqrt_pos.mpr hh).ne'
  have hrv : Real.sqrt (euler Psi x) ≠ 0 := (Real.sqrt_pos.mpr hv).ne'
  have hσ : σ ≠ 0 := (Real.sqrt_pos.mpr (mul_pos hh hv)).ne'
  have hσeq : σ=Real.sqrt h*Real.sqrt (euler Psi x) := Real.sqrt_mul hh.le _
  dsimp only [x] at hrv
  have harg (u : ℝ) : Complex.I*((Real.sqrt h*u:ℝ):ℂ)/(σ:ℂ)=Complex.I*(u:ℂ)*D.invSqrtVariance Y := by
    rw [(D.interior_trace Y hYseg).1,hσeq]
    dsimp only [x]
    push_cast
    field_simp [hrh,hrv]
  have hfreq (u : ℝ) : -Complex.I*(k:ℂ)*((Real.sqrt h*u:ℝ):ℂ)/(σ:ℂ)=
      -Complex.I*(h:ℂ)*(Psi x:ℂ)*(u:ℂ)*D.invSqrtVariance Y := by
    rw [show (k:ℂ)=((h*Psi x:ℝ):ℂ) by exact_mod_cast hroot]
    rw [(D.interior_trace Y hYseg).1,hσeq]
    dsimp only [x]
    push_cast
    field_simp [hrh,hrv]
  have hpoint (u : ℝ) (hu : u ∈ Icc (-τ) τ) : f (Real.sqrt h*u)=A*G u := by
    have hn : ‖(u:ℂ)‖ < 4*D.radius := by
      have habs : |u| ≤ τ := abs_le.mpr ⟨by linarith only [hu.1],hu.2⟩
      have hτ4 : τ < 4*D.radius := by linarith only [hτr,D.radius_pos]
      simpa only [Complex.norm_real,Real.norm_eq_abs] using habs.trans_lt hτ4
    dsimp only [f]
    rw [harg,hfreq]
    exact gaussian_actual_source_integrand_identity p g Ω U L S Bc Yc ν κ hsource D Y hYseg hY.1 (u:ℂ) hn
  have hi : (∫ t : ℝ in -(τ*Real.sqrt h)..τ*Real.sqrt h,f t)=
      (Real.sqrt h:ℂ)*A*(∫ u : ℝ in -τ..τ,G u) := by
    calc _ = Real.sqrt h • ∫ u : ℝ in -τ..τ,f (Real.sqrt h*u) := by
               simpa only [mul_neg,mul_comm (Real.sqrt h) τ] using
                 (intervalIntegral.smul_integral_comp_mul_left f (Real.sqrt h) (a := -τ) (b := τ)).symm
         _ = Real.sqrt h • ∫ u : ℝ in -τ..τ,A*G u := by
               congr 1
               apply intervalIntegral.integral_congr
               intro u hu
               exact hpoint u (by simpa only [uIcc_of_le ((neg_nonpos.mpr hτ.le).trans hτ.le)] using hu)
         _ = _ := by rw [intervalIntegral.integral_const_mul]; change (Real.sqrt h:ℂ)*(A*_) = _; ring
  have hAn : A ≠ 0 := by
    dsimp [A]
    exact_mod_cast div_ne_zero (markedModel_pos_parameter g p hs Y hY).ne' Real.pi_ne_zero
  have hxn : (x:ℂ) ≠ 0 := by exact_mod_cast hx.1.ne'
  have hσn : (σ:ℂ) ≠ 0 := by exact_mod_cast hσ
  push_cast
  change ((x:ℂ)⁻¹^k/(2*(Real.pi:ℂ)*(σ:ℂ))*(∫ t : ℝ in -(τ*Real.sqrt h)..τ*Real.sqrt h,f t))/
    (A*(x:ℂ)⁻¹^k/(σ:ℂ))=premorseIntegral L D h τ ⌊κ*h⌋₊ Y
  rw [hi]
  dsimp only [premorseIntegral,G,gaussianFiniteSourceIntegrand]
  field_simp [hAn,hxn,hσn]
  simp only [gaussianFinitePremorseAmplitude,one_div]

end WP.HigherOrder.V5
