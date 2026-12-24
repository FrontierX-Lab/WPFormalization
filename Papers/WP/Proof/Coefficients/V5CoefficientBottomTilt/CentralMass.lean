import Papers.WP.Proof.Coefficients.V5CoefficientBottomTilt.Displacement

set_option maxHeartbeats 4000000
noncomputable section
namespace WP.V5.CoefficientsVolume.BottomTilt
open Set Filter WP.Coefficients
open scoped Topology

lemma actual_bottom_center_mass : ∃ c : ℝ,0<c ∧ ∃ G : ℕ,2≤G ∧
    ∀ g : ℕ,G≤g → ∀ k : ℕ,(k:ℝ)≤(g:ℝ)/4 → k≤3*g-2 →
      c/Real.sqrt (g:ℝ)≤tiltedKernelMass
        (saddleZeta (((3*g-2-k:ℕ):ℝ)/(complexity g 1:ℝ))) (complexity g 1) (3*g-2-k) := by
  let a : ℝ := saddleZeta 1
  have ha : 0<a := saddleZeta_pos 1 (by norm_num) (by norm_num)
  have har : a≤r 0 := (saddleZeta_spec 1 (by norm_num)).1.2
  obtain ⟨T,hT,hcentral⟩ := tiltedKernelMass_compact_central_lower a ha har
  obtain ⟨C,hC,hmean⟩ := unscaledMean_uniform_linear_variance_bounds
  obtain ⟨N,hN⟩ := exists_nat_ge T
  let D : ℝ := Real.sqrt (2*C*r 0)
  have hr := r_pos 0 ⟨le_rfl,y₀_pos⟩
  have hD : 0<D := Real.sqrt_pos.mpr (by positivity)
  let κ : ℝ := 1/(2*Real.sqrt (2*Real.pi))
  have hκ : 0<κ := by dsimp [κ];positivity
  refine ⟨κ/D,div_pos hκ hD,max N 2,le_max_right _ _,?_⟩
  intro g hg k hkg hk
  have hg2 : 2≤g := (le_max_right _ _).trans hg
  have hgR2 : (2:ℝ)≤g := by exact_mod_cast hg2
  have hgR : (0:ℝ)<g := by exact_mod_cast (show 0<g by omega)
  have hsqr : 0<Real.sqrt (g:ℝ) := Real.sqrt_pos.mpr hgR
  let h : ℕ := complexity g 1
  let m : ℕ := 3*g-2-k
  let ν : ℝ := (m:ℝ)/(h:ℝ)
  let z : ℝ := saddleZeta ν
  have hν : ν∈Icc (1:ℝ) (3/2) := (bottom_mean_and_displacement g k hg2 hkg hk).1
  have hzfull : z∈Icc (0:ℝ) (r 0) := (saddleZeta_spec ν ⟨by linarith [hν.1],hν.2⟩).1
  have hz : z∈Icc a (r 0) := ⟨by
    have hb := (saddleZeta_ordered_lipschitz 1 ν (by norm_num) ⟨by linarith [hν.1],hν.2⟩ hν.1).1
    change a≤z
    linarith,hzfull.2⟩
  have hzp : 0<z := ha.trans_le hz.1
  have hc := bottom_complexity_cast g (by omega)
  have hh : 0<h := by dsimp [h,complexity];omega
  have hhR : 0<(h:ℝ) := by exact_mod_cast hh
  have hTg : T≤(h:ℝ) := by
    have hNg : N≤g := (le_max_left _ _).trans hg
    have hNgR : (N:ℝ)≤g := by exact_mod_cast hNg
    dsimp [h]
    linarith
  have hm : (m:ℝ)=(h:ℝ)*unscaledMean z := by
    rw [(saddleZeta_spec ν ⟨by linarith [hν.1],hν.2⟩).2]
    dsimp [ν]
    field_simp
  have hv : 0<tiltedKernelVariance z := tiltedKernelVariance_pos z hzp hz.2
  have hpm : 0<tiltedKernelMass z h m := tiltedKernelMass_pos z hzp hz.2 h m hh
  let σ : ℝ := Real.sqrt ((h:ℝ)*tiltedKernelVariance z)
  have hσn : 0≤σ := Real.sqrt_nonneg _
  have hσsq : σ^2=(h:ℝ)*tiltedKernelVariance z := Real.sq_sqrt (mul_pos hhR hv).le
  have hDsq : D^2=2*C*r 0 := Real.sq_sqrt (by positivity)
  have hvar : tiltedKernelVariance z≤r 0*C := by
    calc
      _=z*deriv unscaledMean z := rfl
      _≤z*C := mul_le_mul_of_nonneg_left (hmean z hzfull).2.2.2 hzp.le
      _≤r 0*C := mul_le_mul_of_nonneg_right hz.2 hC.le
  have hσupper : σ≤D*Real.sqrt (g:ℝ) := by
    have hb : σ^2≤D^2*(g:ℝ) := by
      rw [hσsq]
      calc
        _≤(h:ℝ)*(r 0*C) := mul_le_mul_of_nonneg_left hvar hhR.le
        _≤(2*(g:ℝ))*(r 0*C) := mul_le_mul_of_nonneg_right (by dsimp [h];linarith) (by positivity)
        _=D^2*(g:ℝ) := by rw [hDsq];ring
    have hgsq := Real.sq_sqrt hgR.le
    nlinarith [mul_pos hD hsqr]
  have hl : κ≤D*Real.sqrt (g:ℝ)*tiltedKernelMass z h m :=
    (hcentral z hz h m hh hTg hm).trans (mul_le_mul_of_nonneg_right hσupper hpm.le)
  have hh' : κ/(D*Real.sqrt (g:ℝ))≤tiltedKernelMass z h m :=
    (div_le_iff₀ (mul_pos hD hsqr)).mpr (by nlinarith only [hl])
  simpa only [div_mul_eq_div_div] using hh'

end WP.V5.CoefficientsVolume.BottomTilt
