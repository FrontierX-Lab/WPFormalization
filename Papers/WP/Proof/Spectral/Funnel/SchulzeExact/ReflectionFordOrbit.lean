import Papers.WP.Proof.Geometry.ParabolicOrbitHighWindow
import Papers.WP.Proof.Geometry.HyperbolicDirichletGeometry
import Papers.WP.Proof.Spectral.Funnel.PingPong.ParabolicComplexAction

/-! The actual normalized reflection cell admits a representative of
all original deck orbits by maximizing physical height in one period. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped MatrixGroups UpperHalfPlane

namespace WP.V5.Spectral.SchulzeExact

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicDirichlet WP.Geometry.HyperbolicCusps
open WP.V5.Task2.CriticalMoving WP.V5.Spectral.FunnelPingPongProof WP.V5.Spectral.FunnelWordProof

theorem parabolicA_cosh_displacement (q : ℝ) (z : ℍ) :
    Real.cosh (dist z (parabolicA q • z)) = 1 + q^2/(2*z.im^2) := by
  have hIm : (parabolicA q • z).im = z.im := by
    have he := congrArg Complex.im (parabolicA_coe_smul q z)
    simpa only [Complex.add_im,Complex.ofReal_im,add_zero,UpperHalfPlane.coe_im] using he
  have hDiff : (z : ℂ) - ((parabolicA q • z : ℍ) : ℂ) = -(q : ℂ) := by
    rw [parabolicA_coe_smul]
    ring
  rw [UpperHalfPlane.cosh_dist,dist_eq_norm,hIm,hDiff,norm_neg,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  ring

/-- A genuine translation bounds the height of every point of each
actual discrete orbit. The bound comes from its nonzero conjugates. -/
theorem parabolic_orbit_height_bounded (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (q : ℝ) (hq : q ≠ 0) (hT : parabolicA q ∈ Γ) (o : ℍ) :
    ∃ Y > (0 : ℝ), ∀ g : Γ, (g • o).im ≤ Y := by
  let T : Γ := ⟨parabolicA q,hT⟩
  let δ := displacementGap Γ o
  let D := 2*(Real.cosh δ-1)
  have hδ : 0 < δ := displacementGap_pos Γ o
  have hD : 0 < D := mul_pos (by norm_num) (sub_pos.mpr (Real.one_lt_cosh.mpr hδ.ne'))
  have hTn : T ≠ 1 := by
    intro h
    have he := congrArg (fun g : Γ => (g.val : SL(2,ℝ)).val 0 1) h
    exact hq (by simpa [T,parabolicA] using he)
  refine ⟨Real.sqrt (q^2/D),Real.sqrt_pos.mpr (div_pos (sq_pos_of_ne_zero hq) hD),?_⟩
  intro g
  let z : ℍ := g • o
  have hConj : g⁻¹*T*g ≠ 1 := by
    intro h
    have he := congrArg (fun k : Γ => g*k*g⁻¹) h
    exact hTn (by simpa [mul_assoc] using he)
  have hGap := displacementGap_le_mover Γ o (g⁻¹*T*g) hConj
  have hIso : dist o ((g⁻¹*T*g) • o) = dist z (parabolicA q • z) := by
    rw [← (isometry_smul ℍ (g : SL(2, ℝ))).dist_eq]
    change dist z ((g : SL(2,ℝ)) • (((g⁻¹*T*g : Γ) : SL(2,ℝ)) • o)) = _
    rw [← mul_smul,← Subgroup.coe_mul,show g*(g⁻¹*T*g) = T*g by simp [mul_assoc],Subgroup.coe_mul,
      mul_smul]
    rfl
  rw [hIso] at hGap
  have hC : Real.cosh δ ≤ Real.cosh (dist z (parabolicA q • z)) :=
    Real.cosh_le_cosh.mpr (by
      simpa only [abs_of_nonneg hδ.le,abs_of_nonneg dist_nonneg] using hGap)
  rw [parabolicA_cosh_displacement] at hC
  have hY : 0 < z.im := z.im_pos
  have hA : (Real.cosh δ-1)*(2*z.im^2) ≤ q^2 :=
    (le_div_iff₀ (by positivity : 0 < 2*z.im^2)).mp (by linarith only [hC])
  apply (Real.le_sqrt hY.le (by positivity : 0 ≤ q^2/D)).mpr
  apply (le_div_iff₀ hD).mpr
  simpa only [D,mul_assoc,mul_comm,mul_left_comm] using hA

/-- A true original orbit has a maximum-height point inside a closed
period strip of its original translation. -/
theorem exists_parabolic_orbit_height_max (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (q : ℝ) (hq : q ≠ 0) (hT : parabolicA q ∈ Γ)
    (a : ℝ) (o : ℍ) :
    ∃ g : Γ, (g • o).re ∈ Icc a (a+|q|) ∧ ∀ k : Γ, (k • o).im ≤ (g • o).im := by
  classical
  obtain ⟨Y,_,hY⟩ := parabolic_orbit_height_bounded Γ q hq hT o
  let T : Γ := ⟨parabolicA q,hT⟩
  let S : Set Γ := {g | (g • o).re ∈ Icc a (a+|q|) ∧ o.im ≤ (g • o).im}
  have hReduce (g : Γ) : ∃ h : Γ, (h • o).re ∈ Icc a (a+|q|) ∧ (h • o).im = (g • o).im := by
    obtain ⟨n,hn⟩ := exists_signed_period_reduce q hq a (g • o).re
    refine ⟨T^n*g,?_⟩
    have hAct : (((T^n*g) • o : ℍ) : ℂ) = ((g • o : ℍ) : ℂ) + (((n:ℝ)*q : ℝ) : ℂ) := by
      change ((((T^n*g : Γ) : SL(2,ℝ)) • o : ℍ) : ℂ) = _
      rw [Subgroup.coe_mul,Subgroup.coe_zpow,mul_smul]
      exact parabolicA_zpow_coe_smul q n (g • o)
    have hR := congrArg Complex.re hAct
    have hI := congrArg Complex.im hAct
    simp only [Complex.add_re,Complex.ofReal_re,UpperHalfPlane.coe_re] at hR
    simp only [Complex.add_im,Complex.ofReal_im,UpperHalfPlane.coe_im,add_zero] at hI
    exact ⟨⟨by linarith only [hR,hn.1],by linarith only [hR,hn.2]⟩,hI⟩
  let K := horizontalCoordinates.symm ''
    (Icc a (a+|q|) ×ˢ Icc (Real.log o.im) (Real.log Y))
  have hK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).image horizontalCoordinates.symm.continuous
  have hF : S.Finite := by
    refine (finite_disjoint_inter_image (Γ := Γ) (K := {o}) (L := K) isCompact_singleton hK).subset ?_
    intro g hg
    refine ⟨g • o,⟨o,by simp,rfl⟩,?_⟩
    refine ⟨horizontalCoordinates (g • o),?_,horizontalCoordinates.symm_apply_apply _⟩
    exact ⟨hg.1,Real.log_le_log o.im_pos hg.2,Real.log_le_log (g • o).im_pos (hY g)⟩
  have hNonempty : hF.toFinset.Nonempty := by
    obtain ⟨g,hRg,hIg⟩ := hReduce 1
    exact ⟨g,hF.mem_toFinset.mpr ⟨hRg,by simpa only [one_smul,hIg,le_refl]⟩⟩
  obtain ⟨g,hFg,hg⟩ := hF.toFinset.exists_max_image (fun k : Γ => (k • o).im) hNonempty
  have hSg := hF.mem_toFinset.mp hFg
  refine ⟨g,hSg.1,?_⟩
  intro k
  by_cases hK : o.im ≤ (k • o).im
  · obtain ⟨h,hR,hI⟩ := hReduce k
    have hSh : h ∈ S := ⟨hR,by rw [hI]; exact hK⟩
    simpa only [hI] using hg h (hF.mem_toFinset.mpr hSh)
  · exact (le_of_not_ge hK).trans hSg.2

private theorem parabolicB_height (w : ℝ) (z : ℍ) :
    (parabolicB w • z).im = z.im / Complex.normSq (1-(w : ℂ)*(z : ℂ)) := by
  change (((parabolicB w • z : ℍ) : ℂ)).im = _
  rw [parabolicB_coe_smul,Complex.div_im]
  congr 1
  simp only [Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,Complex.one_re,
    Complex.one_im,Complex.ofReal_re,Complex.ofReal_im,UpperHalfPlane.coe_re,UpperHalfPlane.coe_im,
    zero_add,add_zero,zero_sub,mul_zero,sub_zero,zero_mul]
  ring

/-- The second marked cusp displacement controls the exact physical
height in its inverted frame. -/
theorem parabolicB_cosh_displacement (w : ℝ) (z : ℍ) :
    2*(Real.cosh (dist z (parabolicB w • z))-1) = (w*‖(z : ℂ)‖^2/z.im)^2 := by
  let d := 1-(w : ℂ)*(z : ℂ)
  have hd : d ≠ 0 := by
    intro h
    by_cases hw : w = 0
    · simpa only [d,hw,Complex.ofReal_zero,zero_mul,sub_zero,one_ne_zero] using h
    · have h' := congrArg Complex.im h
      simp only [d,Complex.sub_im,Complex.one_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
        UpperHalfPlane.coe_im,zero_mul,add_zero,zero_sub,Complex.zero_im,neg_eq_zero] at h'
      exact (mul_ne_zero hw z.im_ne_zero) h'
  have hDiff : (z : ℂ) - ((parabolicB w • z : ℍ) : ℂ) = (-(w : ℂ)*(z : ℂ)^2)/d := by
    rw [parabolicB_coe_smul,← show 1-(w : ℂ)*(z : ℂ)=d from rfl]
    change (z : ℂ) - (z : ℂ)/d = _
    apply (eq_div_iff hd).mpr
    rw [sub_mul,div_mul_cancel₀ _ hd]
    unfold d
    ring
  have hD : Complex.normSq d ≠ 0 := (Complex.normSq_pos.mpr hd).ne'
  rw [UpperHalfPlane.cosh_dist,dist_eq_norm,Complex.sq_norm,hDiff,parabolicB_height,
    Complex.normSq_div,← Complex.sq_norm,norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,norm_pow]
  change 2*(1 + (|w| * ‖(z : ℂ)‖^2)^2 / Complex.normSq d /
    (2*z.im*(z.im/Complex.normSq d))-1) = _
  rw [mul_pow,sq_abs]
  field_simp [hD,z.im_ne_zero] <;> ring

/-- The closed reflected Ford cell contains a representative of each
original normalized orbit. Both circle inequalities follow from the
actual height comparison with the original second generator. -/
theorem exists_normalized_reflection_cell_representative (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (w : ℝ) (hw : 0 < w)
    (hA : parabolicA 2 ∈ Γ) (hB : parabolicB w ∈ Γ) (o : ℍ) :
    ∃ g : Γ, let z : ℍ := g • o
      |z.re| ≤ 1 ∧ |z.re| * (2/w - |z.re|) ≤ z.im^2 := by
  obtain ⟨g,hR,hZ⟩ := exists_parabolic_orbit_height_max Γ 2 (by norm_num) hA (-1) o
  let z : ℍ := g • o
  have hR' : (g • o).re ≤ (-1 : ℝ) + |(2 : ℝ)| := hR.2
  norm_num at hR'
  have hAbs : |z.re| ≤ 1 := abs_le.mpr ⟨hR.1,hR'⟩
  have hD (v : ℝ) (hv : v ≠ 0) (hV : parabolicB v ∈ Γ) :
      1 ≤ Complex.normSq (1-(v : ℂ)*(z : ℂ)) := by
    let B : Γ := ⟨parabolicB v,hV⟩
    have hM : (parabolicB v • z).im ≤ z.im := by
      have h := hZ (B*g)
      rw [mul_smul] at h
      exact h
    rw [parabolicB_height v z] at hM
    have hP : 0 < Complex.normSq (1-(v : ℂ)*(z : ℂ)) := by
      apply Complex.normSq_pos.mpr
      intro h
      have h' := congrArg Complex.im h
      simp only [Complex.sub_im,Complex.one_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
        UpperHalfPlane.coe_im,UpperHalfPlane.coe_re,zero_mul,add_zero,zero_sub,Complex.zero_im,
        neg_eq_zero] at h'
      exact (mul_ne_zero hv z.im_ne_zero) h'
    have hLe := (div_le_iff₀ hP).mp hM
    by_contra hNeg
    have hPos := mul_pos z.im_pos (sub_pos.mpr (lt_of_not_ge hNeg))
    nlinarith only [hLe,hPos]
  have hCircle (v : ℝ) (hv : v ≠ 0) (hV : parabolicB v ∈ Γ) :
      2/v*z.re ≤ z.re^2+z.im^2 := by
    have h := hD v hv hV
    have hNorm : Complex.normSq (1-(v : ℂ)*(z : ℂ)) = (1-v*z.re)^2+(v*z.im)^2 := by
      rw [Complex.normSq_apply]
      simp only [Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,Complex.one_re,
        Complex.one_im,Complex.ofReal_re,Complex.ofReal_im,UpperHalfPlane.coe_re,UpperHalfPlane.coe_im,
        zero_add,add_zero,zero_sub,mul_zero,sub_zero,zero_mul]
      ring
    rw [hNorm] at h
    apply (mul_le_mul_iff_right₀ (sq_pos_of_ne_zero hv)).mp
    have hEq : v^2*(2/v*z.re) = 2*v*z.re := by field_simp [hv]
    rw [hEq]
    nlinarith only [h]
  refine ⟨g,hAbs,?_⟩
  by_cases hSign : 0 ≤ z.re
  · rw [abs_of_nonneg hSign]
    nlinarith only [hCircle w hw.ne' hB]
  · have hInv : parabolicB (-w) ∈ Γ := by
      have h := Γ.inv_mem hB
      rw [← zpow_neg_one,parabolicB_zpow] at h
      simpa only [Int.cast_neg,Int.cast_one,neg_one_mul] using h
    have h := hCircle (-w) (neg_ne_zero.mpr hw.ne') hInv
    rw [div_neg] at h
    rw [abs_of_nonpos (le_of_not_ge hSign)]
    nlinarith only [h]

end WP.V5.Spectral.SchulzeExact
