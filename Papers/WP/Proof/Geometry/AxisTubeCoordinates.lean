import Papers.WP.Proof.Geometry.CyclicCoordinateArea

noncomputable section
open scoped UpperHalfPlane
open Set Metric
namespace WP.Geometry.HyperbolicModel.Axial.CyclicCoordinates

theorem norm_coe_pos (z:ℍ) : 0<‖(z:ℂ)‖ := norm_pos_iff.mpr z.ne_zero

theorem cosh_dist_axis (z:ℍ) (t:ℝ) :
    Real.cosh (dist z (axis t))=
      (‖(z:ℂ)‖^2+(Real.exp t)^2)/(2*z.im*Real.exp t) := by
  rw [UpperHalfPlane.cosh_dist,Complex.dist_eq,Complex.sq_norm,Complex.sq_norm]
  simp only [Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    UpperHalfPlane.coe_re,UpperHalfPlane.coe_im,axis_re,axis_im,sub_zero]
  field_simp
  ring

theorem cosh_axis_transverse_distance (z:ℍ) :
    Real.cosh (Real.arsinh |z.re/z.im|)=‖(z:ℂ)‖/z.im := by
  rw [Real.cosh_arsinh]
  apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (div_nonneg (norm_nonneg _) z.im_pos.le)).mp
  rw [Real.sq_sqrt (by positivity),sq_abs,div_pow,div_pow,Complex.sq_norm]
  simp only [Complex.normSq_apply,UpperHalfPlane.coe_re,UpperHalfPlane.coe_im]
  field_simp
  ring

theorem transverse_distance_le_dist_axis (z:ℍ) (t:ℝ) :
    Real.arsinh |z.re/z.im|≤dist z (axis t) := by
  have hc : Real.cosh (Real.arsinh |z.re/z.im|)≤Real.cosh (dist z (axis t)) := by
    rw [cosh_axis_transverse_distance,cosh_dist_axis,
      div_le_div_iff₀ z.im_pos (by positivity)]
    have he := Real.exp_pos t
    nlinarith [sq_nonneg (‖(z:ℂ)‖-Real.exp t),z.im_pos]
  have hh := Real.cosh_le_cosh.mp hc
  rwa [abs_of_nonneg (Real.arsinh_nonneg_iff.mpr (abs_nonneg _)),abs_of_nonneg dist_nonneg] at hh

theorem dist_axis_nearest (z:ℍ) :
    dist z (axis (Real.log ‖(z:ℂ)‖))=Real.arsinh |z.re/z.im| := by
  apply Real.cosh_injOn (show dist z _∈Ici 0 from dist_nonneg)
    (show Real.arsinh |z.re/z.im|∈Ici 0 from Real.arsinh_nonneg_iff.mpr (abs_nonneg _))
  rw [cosh_dist_axis,cosh_axis_transverse_distance,Real.exp_log (norm_coe_pos z)]
  field_simp
  ring

/-- Exact distance to the actual unit-speed imaginary axis, not a chosen
coordinate width or an assumed collar metric. -/
theorem infDist_axis (z:ℍ) :
    Metric.infDist z (range axis)=Real.arsinh |z.re/z.im| := by
  apply le_antisymm
  · rw [←dist_axis_nearest]
    exact Metric.infDist_le_dist_of_mem (mem_range_self _)
  · apply (Metric.le_infDist (range_nonempty axis)).mpr
    rintro _ ⟨t,rfl⟩
    exact transverse_distance_le_dist_axis z t

theorem axis_tube_coordinates (w:ℝ) :
    planeCoordinates '' {z:ℍ | Metric.infDist z (range axis)<w}=
      Ioo (-Real.sinh w) (Real.sinh w) ×ˢ (univ:Set ℝ) := by
  ext p
  rw [planeCoordinates.image_eq_preimage_symm]
  change Metric.infDist (planeCoordinates.symm p) (range axis)<w ↔ _
  rw [infDist_axis,←Real.sinh_lt_sinh,Real.sinh_arsinh]
  change |(p.1*Real.exp p.2)/Real.exp p.2|<Real.sinh w ↔ _
  rw [mul_div_cancel_right₀ _ (Real.exp_ne_zero _),abs_lt]
  simp only [mem_prod,mem_Ioo,mem_univ,and_true]

end WP.Geometry.HyperbolicModel.Axial.CyclicCoordinates
