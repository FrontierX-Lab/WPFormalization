import Papers.WP.Proof.Analysis.Painleve.GIKM.AdjacentNativePolynomial

/-! Full original NativeSmall.upper and selected anti-Stokes decay for the
actual index-one family member, derived only from its proved original fields. -/
noncomputable section
namespace WP.Analysis.PainleveAdjacentActual
open Complex Set Filter PainleveNativeActual PainleveGIKMActual
open WP.External.PainleveAnalytic hiding action
open scoped Topology

/-- The actual fixed N=1 PI error gives native O(x^-4) on the full original
upper native angular interval. No exponential estimate is assumed. -/
theorem family_one_native_sector_decay (ε : ℝ) (hε : 0 < ε) (hεπ : ε < Real.pi / 4) :
    ∃ C R : ℝ, 0 < C ∧ 0 < R ∧ ∀ t θ : ℝ, R ≤ t →
      -Real.pi / 2 + ε < θ → θ < 3 * Real.pi / 4 →
      ‖nativeTransform (family 1) (ray θ t)‖ ≤ C * Real.rpow t (-4) := by
  obtain ⟨C, R, hC, _hR, hErr⟩ := family_fixed_algebraic 1 1 (2 * ε / 5)
    (by positivity) (by linarith [Real.pi_pos])
  obtain ⟨T, hT, hRadius⟩ := coordinate_radius_eventually_large R
  refine ⟨C * action ^ 4, T, mul_pos hC (pow_pos action_pos _), hT, ?_⟩
  intro t θ ht hθl hθu
  have ht0 : 0 < t := hT.trans_le ht
  have hb : 0 < t / action := div_pos ht0 action_pos
  have hLo : -Real.pi < θ := by linarith [Real.pi_pos]
  have hHi : θ < Real.pi := by linarith [Real.pi_pos]
  have hl : -6 * Real.pi / 5 + 4 * Real.pi * (1 : ℤ) / 5 + 2 * ε / 5 ≤ 4 * θ / 5 := by
    norm_num
    linarith
  have hu : 4 * θ / 5 ≤ 2 * Real.pi / 5 + 4 * Real.pi * (1 : ℤ) / 5 - 2 * ε / 5 := by
    norm_num
    linarith [Real.pi_pos]
  have herr := hErr (Real.rpow (t / action) (4 / 5)) (4 * θ / 5)
    (hRadius t ht).le hl hu
  rw [← coordinate_ray t θ ht0 hLo hHi.le,
    original_polynomial_one_native t θ ht0 hLo hHi.le] at herr
  norm_num at herr
  have hqnorm : ‖fifthRoot (ray θ t) ^ 2‖ = Real.rpow (t / action) (2 / 5) := by
    rw [fifthRoot_ray_pow t θ ht0 hLo hHi.le 2]
    simpa using native_polar_norm (t / action) θ (2 / 5) hb
  have hx0 : ray θ t ≠ 0 :=
    Complex.slitPlane_ne_zero (PainleveBorel.ray_mem_slit_of_angle ht0 hLo hHi)
  calc
    _ = ‖family 1 (coordinate (ray θ t)) - nativeFirstPolynomial (ray θ t)‖ /
          Real.rpow (t / action) (2 / 5) := by
      rw [nativeTransform_eq_original_error 1 _ hx0, norm_div, hqnorm]
    _ ≤ C * Real.rpow (Real.rpow (t / action) (4 / 5)) (-9 / 2) /
          Real.rpow (t / action) (2 / 5) := by
      apply div_le_div_of_nonneg_right _ (Real.rpow_nonneg hb.le _)
      simpa only [Real.rpow_eq_pow, neg_div] using herr
    _ = _ := by
      rw [mul_div_assoc, native_decay_power_identity t ht0]
      ring

/-- Every original NativeSmall.upper field holds for the same actual
rotation-defined family member. -/
theorem family_one_nativeSmall : NativeSmall .upper (nativeTransform (family 1)) := by
  refine ⟨family_one_native_analytic, ?_, ?_⟩
  · intro x hx hh
    obtain ⟨ε, R, hε, _hεπ, hR, hx⟩ := hx
    have hxp := PainleveBorel.nativeDomain_coordinate_slit .upper hε hR hx
    exact nativeTransform_ode_of_pi (family 1) (family_ode 1) x
      (slit_input_ne_zero hxp) hxp hh
  · intro ε hε _hεπ
    let ε' : ℝ := min (ε / 2) (Real.pi / 8)
    have he' : 0 < ε' := lt_min (by positivity) (by positivity)
    have he'π : ε' < Real.pi / 4 := by
      have hp := min_le_right (ε / 2) (Real.pi / 8)
      dsimp [ε']
      linarith [Real.pi_pos]
    obtain ⟨C, R, hC, hR, hd⟩ := family_one_native_sector_decay ε' he' he'π
    refine ⟨C, R, hC, hR, ?_⟩
    intro t θ ht hθ
    obtain ⟨hθl, hθu⟩ := abs_le.mp hθ
    have hle : ε' ≤ ε / 2 := min_le_left _ _
    exact hd t θ ht (by linarith) (by linarith [Real.pi_pos])

/-- The selected +i∞ ray is inside the actual k=1 algebraic sector, hence
its transformed solution has the required actual fourth-order decay there. -/
theorem family_one_native_selected_decay :
    ∃ C R : ℝ, 0 < C ∧ 0 < R ∧ ∀ t : ℝ, R ≤ t →
      ‖nativeTransform (family 1) (ray (Real.pi / 2) t)‖ ≤ C * Real.rpow t (-4) := by
  obtain ⟨C, R, hC, hR, hd⟩ := family_one_native_sector_decay (Real.pi / 8)
    (by positivity) (by linarith [Real.pi_pos])
  exact ⟨C, R, hC, hR, fun t ht => hd t _ ht (by linarith [Real.pi_pos])
    (by linarith [Real.pi_pos])⟩

end WP.Analysis.PainleveAdjacentActual
