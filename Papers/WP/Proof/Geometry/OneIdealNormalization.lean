import Papers.WP.Proof.Geometry.OneIdealCanonicalArea

noncomputable section
open scoped UpperHalfPlane MatrixGroups
open Set
open WP.Geometry.EuclideanConvexFan

namespace WP.Geometry.HyperbolicGaussBonnet

/-- A positive-height point has a genuine circle parameter in(0,π). -/
theorem oneIdeal_arg_mem (p : ℍ) (c : ℝ) : ((p : ℂ) - (c : ℂ)).arg ∈ Ioo 0 Real.pi := by
  have hi : 0 < ((p : ℂ) - (c : ℂ)).im := by simpa using p.im_pos
  have hn := Complex.arg_nonneg_iff.mpr hi.le
  have he : ((p : ℂ) - (c : ℂ)).arg ≠ 0 := by
    intro hz
    have hh := (Complex.arg_eq_zero_iff.mp hz).2
    linarith
  exact ⟨lt_of_le_of_ne hn he.symm, Complex.arg_lt_pi_iff.mpr (Or.inr hi.ne')⟩

/-- The actual circle and two strictly ordered polar parameters are constructed from any
finite points with distinct ordered horizontal coordinates. No parameter frame is supplied. -/
theorem exists_oneIdeal_circle_parameters (p q : ℍ) (hx : p.re < q.re) :
    ∃ c R a b : ℝ, ∃ hR : 0 < R, ∃ ha : a ∈ Ioo 0 Real.pi, ∃ hb : b ∈ Ioo 0 Real.pi,
      a < b ∧ oneIdealCirclePoint c R b hR hb = p ∧ oneIdealCirclePoint c R a hR ha = q := by
  let c := (q.re ^ 2 + q.im ^ 2 - p.re ^ 2 - p.im ^ 2) / (2 * (q.re - p.re))
  let R := ‖(p : ℂ) - (c : ℂ)‖
  let a := ((q : ℂ) - (c : ℂ)).arg
  let b := ((p : ℂ) - (c : ℂ)).arg
  have hc : 2 * (q.re - p.re) * c = q.re ^ 2 + q.im ^ 2 - p.re ^ 2 - p.im ^ 2 := by
    dsimp only [c]
    field_simp [(sub_pos.mpr hx).ne']
  have hR : 0 < R := norm_pos_iff.mpr (by
    intro he
    have hh := congrArg Complex.im he
    have hi : p.im = 0 := by simpa using hh
    exact p.im_pos.ne' hi)
  have hpR : R ^ 2 = (p.re - c) ^ 2 + p.im ^ 2 := by
    dsimp only [R]
    rw [Complex.sq_norm]
    simp [Complex.normSq_apply, sq]
  have hqR : (q.re - c) ^ 2 + q.im ^ 2 = R ^ 2 := by nlinarith
  have hqn : ‖(q : ℂ) - (c : ℂ)‖ = R := by
    apply (sq_eq_sq₀ (norm_nonneg _) hR.le).mp
    rw [Complex.sq_norm]
    simpa [Complex.normSq_apply, sq] using hqR
  have ha : a ∈ Ioo 0 Real.pi := oneIdeal_arg_mem q c
  have hb : b ∈ Ioo 0 Real.pi := oneIdeal_arg_mem p c
  have hpb : circleCurve c R b = (p : ℂ) := by
    apply Complex.ext
    · change c + R * Real.cos b = p.re
      have he := Complex.norm_mul_cos_arg ((p : ℂ) - (c : ℂ))
      change R * Real.cos b = p.re - c at he
      linarith
    · change R * Real.sin b = p.im
      simpa only [Complex.sub_im, UpperHalfPlane.coe_im, Complex.ofReal_im, sub_zero]
        using Complex.norm_mul_sin_arg ((p : ℂ) - (c : ℂ))
  have hqa : circleCurve c R a = (q : ℂ) := by
    apply Complex.ext
    · change c + R * Real.cos a = q.re
      have he := Complex.norm_mul_cos_arg ((q : ℂ) - (c : ℂ))
      rw [hqn] at he
      change R * Real.cos a = q.re - c at he
      linarith
    · change R * Real.sin a = q.im
      have he := Complex.norm_mul_sin_arg ((q : ℂ) - (c : ℂ))
      simpa only [hqn, Complex.sub_im, UpperHalfPlane.coe_im, Complex.ofReal_im, sub_zero] using he
  have hab : a < b := by
    by_contra! hba
    have he := Real.strictAntiOn_cos.antitoneOn ⟨hb.1.le, hb.2.le⟩ ⟨ha.1.le, ha.2.le⟩ hba
    have hl := congrArg Complex.re hpb
    have hr := congrArg Complex.re hqa
    change c + R * Real.cos b = p.re at hl
    change c + R * Real.cos a = q.re at hr
    nlinarith
  exact ⟨c, R, a, b, hR, ha, hb, hab, UpperHalfPlane.coe_injective hpb,
    UpperHalfPlane.coe_injective hqa⟩

/-- A real SL frame sending the arbitrary actual ideal vertex to infinity exists.
The nondegenerate original triple forces distinct transformed horizontal coordinates. -/
theorem exists_oneIdeal_infinity_frame (u : ℂ) (hu : ‖u‖ = 1) (p q : ℍ)
    (hnd : orient u (klein p) (klein q) ≠ 0) :
    ∃ T : SL(2, ℝ), kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ T) u = Complex.I ∧
      (T • p).re ≠ (T • q).re := by
  have hu0 : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; norm_num)
  have hne : -u ≠ u := by
    intro he
    apply hu0
    have hr := congrArg Complex.re he
    have hi := congrArg Complex.im he
    apply Complex.ext <;> simp only [Complex.zero_re, Complex.zero_im]
    · simp only [Complex.neg_re] at hr
      linarith
    · simp only [Complex.neg_im] at hi
      linarith
  let S := arbitraryIdealFrame (-u) u (by simpa using hu) hu hne
  let T := S⁻¹
  have he := arbitraryIdealFrame_endpoints (-u) u (by simpa using hu) hu hne
  have hI : kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ T) u = Complex.I := by
    have h := (slKlein_inverse_ideal_images S).2
    rw [he.2] at h
    exact h
  refine ⟨T, hI, ?_⟩
  intro hx
  let g := Matrix.SpecialLinearGroup.mapGL ℝ T
  have hz := idealFrame_cross_action_identity g u (klein p) (klein q)
    (slKleinDenom_pos_closedDisk T u hu.le).ne'
    (kleinActionDenom_pos g _ (klein_norm_lt_one p)).ne'
    (kleinActionDenom_pos g _ (klein_norm_lt_one q)).ne'
  have hs (z : ℍ) : g • z = T • z := rfl
  have hd : g.val.det = 1 := by simp [g]
  change _ * _ * _ * orient (kleinAction g u) (kleinAction g (klein p))
    (kleinAction g (klein q)) = 8 * g.val.det ^ 3 * orient u (klein p) (klein q) at hz
  rw [show kleinAction g u = Complex.I from hI, kleinAction_klein, kleinAction_klein,
    hs, hs, hd] at hz
  have hor := oneIdeal_orient_I_identity (T • p) (T • q)
  have hzero : orient Complex.I (klein (T • p)) (klein (T • q)) = 0 := by
    rw [hx, sub_self, mul_zero] at hor
    have hpos := mul_pos (kleinDenom_pos (T • p)) (kleinDenom_pos (T • q))
    nlinarith
  rw [hzero, mul_zero] at hz
  exact hnd (by nlinarith)

end WP.Geometry.HyperbolicGaussBonnet
