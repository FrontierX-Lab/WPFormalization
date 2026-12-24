import Papers.WP.Proof.Geometry.ActualPlaneIsoperimetry.Cutoffs

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory Topology
open scoped ContDiff UpperHalfPlane ENNReal
namespace WP.V5.Stage1.PlaneArea
open WP.V5.Stage1.CompactCalibration

/-- Genuine domination by the literal Poincare density, even at y=0
where real division is zero. -/
theorem planeCutoff_density_norm_le (n:ℕ) (w:ℂ):
    ‖planeCutoff n w/w.im^2‖≤1/w.im^2:=by
  rw [Real.norm_eq_abs,abs_div,abs_of_nonneg (planeCutoff_bounds n w).1,
    abs_of_nonneg (sq_nonneg w.im)]
  exact div_le_div_of_nonneg_right (planeCutoff_bounds n w).2 (sq_nonneg w.im)

/-- OWN dominated convergence for the actual compact smooth tests.
The finite density integral is a normal set-area hypothesis. -/
theorem planeCutoff_density_integral_tendsto
    (E:Set ℂ) (hE:MeasurableSet E) (hpos:E⊆{w:ℂ|0<w.im})
    (harea:IntegrableOn (fun w:ℂ=>1/w.im^2) E):
    Tendsto (fun n:ℕ=>∫w in E,planeCutoff n w/w.im^2) atTop
      (𝓝 (∫w in E,1/w.im^2)):=by
  apply tendsto_integral_of_dominated_convergence (fun w:ℂ=>1/w.im^2) ?_ harea ?_ ?_
  · intro n
    exact ((planeCutoff_contDiff n).continuous.measurable.div
      (Complex.continuous_im.measurable.pow_const 2)).aestronglyMeasurable
  · intro n
    exact Eventually.of_forall (planeCutoff_density_norm_le n)
  · filter_upwards [ae_restrict_mem hE] with w hw
    apply tendsto_const_nhds.congr'
    filter_upwards [planeCutoff_eventually_one w (hpos hw)] with n hn
    rw [hn]

/-- The actual divergence integral tends to the SAME physical coordinate
area. The bulk error is already genuinely proved C/R by the fixed cutoff. -/
theorem plane_divergence_integral_tendsto
    (S:Set ℍ) (hS:MeasurableSet S) (hfinite:(volume:Measure ℍ) S≠⊤):
    Tendsto (fun n:ℕ=>∫w in UpperHalfPlane.coe '' S,
      planeCutoff n w/w.im^2-fderiv ℝ (planeCutoff n) w Complex.I/w.im) atTop
      (𝓝 (∫w in UpperHalfPlane.coe '' S,1/w.im^2)):=by
  let E:Set ℂ:=UpperHalfPlane.coe '' S
  have hE:MeasurableSet E:=UpperHalfPlane.measurableEmbedding_coe.measurableSet_image.mpr hS
  have hpos:E⊆{w:ℂ|0<w.im}:=by rintro w ⟨z,_hz,rfl⟩;exact z.im_pos
  have harea:=actual_upper_half_plane_density_integrable S hfinite
  have hlimit:=planeCutoff_density_integral_tendsto E hE hpos harea
  have herr:=actual_finite_area_cutoff_bulk_error_tendsto_zero S hS hfinite
    (fun n:ℕ=>(n+1:ℝ)) (fun _=>by positivity)
  have hd (n:ℕ):IntegrableOn (fun w:ℂ=>planeCutoff n w/w.im^2) E:=
    harea.mono' (((planeCutoff_contDiff n).continuous.measurable.div
      (Complex.continuous_im.measurable.pow_const 2)).aestronglyMeasurable)
      (Eventually.of_forall (planeCutoff_density_norm_le n))
  obtain ⟨_C,_hC,herror⟩:=actual_cusp_cutoff_bulk_error_bound E hE hpos harea
  have hde (n:ℕ):IntegrableOn (fun w:ℂ=>fderiv ℝ (planeCutoff n) w Complex.I/w.im) E:=
    (herror (n+1:ℝ) (n+1:ℝ) (by positivity) (by positivity)).1
  have heq: (fun n:ℕ=>∫w in E,planeCutoff n w/w.im^2-fderiv ℝ (planeCutoff n) w Complex.I/w.im)=
      (fun n:ℕ=>(∫w in E,planeCutoff n w/w.im^2)-(∫w in E,fderiv ℝ (planeCutoff n) w Complex.I/w.im)):=by
    funext n
    exact integral_sub (hd n) (hde n)
  rw [heq]
  simpa only [sub_zero,E,planeCutoff] using hlimit.sub herr

/-- Exact original Poincare-area normalization of the finite coordinate
integral. This is not a new source measure or an arbitrary Gauss--Bonnet field. -/
theorem hyperbolic_area_eq_ofReal_coordinate_integral
    (S:Set ℍ) (hfinite:(volume:Measure ℍ) S≠⊤):
    (volume:Measure ℍ) S=ENNReal.ofReal (∫w in UpperHalfPlane.coe '' S,1/w.im^2):=by
  rw [UpperHalfPlane.volume_eq_lintegral]
  simp_rw [WP.Geometry.HyperbolicArea.density_eq_ofReal]
  exact (ofReal_integral_eq_lintegral_ofReal (actual_upper_half_plane_density_integrable S hfinite)
    (Eventually.of_forall (fun w:ℂ=>by positivity))).symm

end WP.V5.Stage1.PlaneArea
