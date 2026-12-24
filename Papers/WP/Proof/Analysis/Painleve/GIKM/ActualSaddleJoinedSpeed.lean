import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualSaddleJoinedGeometry

/-! The original joined spectral contour has a literal right derivative with a uniform bound. -/

noncomputable section
set_option autoImplicit false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex Filter Set PainleveSpectralConeActual
open scoped Topology

/-- The actual velocity is the arm derivative or the radial velocity at and beyond the join. -/
def saddleJoinedVelocity (a Q θ R σ t : ℝ) : ℂ :=
  if t < Q then ((-σ : ℝ) : ℂ) * saddleContourDeriv a (-σ * t)
  else ((2 * a * (Real.sqrt R + (t - Q)) : ℝ) : ℂ) * exp (I * ((σ * θ : ℝ) : ℂ))

private theorem saddleJoinedPath_eq_ray {a Q θ R σ t : ℝ} (hR : 0 ≤ R)
    (hJoin : spectralConeRay R θ = saddleContour 1 (-Q)) (hσ : σ = 1 ∨ σ = -1) (ht : Q ≤ t) :
    saddleJoinedPath a Q θ R σ t = spectralConeRay (saddleJoinedRadius a Q R t) (σ * θ) := by
  rcases eq_or_lt_of_le ht with rfl | ht'
  · rw [saddleJoinedPath, ite_eq_left le_rfl, saddleJoinedRadius, sub_self, add_zero, Real.sq_sqrt hR]
    have h := saddleContour_radial_join_scale hJoin a
    rcases hσ with rfl | rfl
    · simpa only [one_mul, neg_one_mul] using h.1.symm
    · simpa only [neg_neg, one_mul, neg_one_mul] using h.2.symm
  · exact ite_eq_right ht'.not_ge

/-- Right differentiation preserves both actual pieces of the physical path and the join. -/
theorem saddleJoinedPath_hasDerivWithinAt {a Q θ R σ t : ℝ} (hR : 0 ≤ R)
    (hJoin : spectralConeRay R θ = saddleContour 1 (-Q)) (hσ : σ = 1 ∨ σ = -1) :
    HasDerivWithinAt (saddleJoinedPath a Q θ R σ) (saddleJoinedVelocity a Q θ R σ t) (Ici t) t := by
  by_cases ht : t < Q
  · have hLine : HasDerivAt (fun s : ℝ => -σ * s) (-σ) t := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul (-σ)
    have hD := (saddleContour_hasDerivAt a (-σ * t)).scomp t hLine
    have hDeriv : HasDerivAt (fun s : ℝ => saddleContour a (-σ * s))
        (((-σ : ℝ) : ℂ) * saddleContourDeriv a (-σ * t)) t := hD
    have hEq : saddleJoinedPath a Q θ R σ =ᶠ[𝓝 t] fun s => saddleContour a (-σ * s) := by
      filter_upwards [(Iio_mem_nhds ht : Iio Q ∈ 𝓝 t)] with s hs
      exact ite_eq_left (le_of_lt hs)
    rw [saddleJoinedVelocity, ite_eq_left ht]
    exact (hDeriv.congr_of_eventuallyEq hEq).hasDerivWithinAt
  · have hRadius : HasDerivAt (saddleJoinedRadius a Q R) (2 * a * (Real.sqrt R + (t - Q))) t := by
      unfold saddleJoinedRadius
      apply (((((hasDerivAt_id t).sub_const Q).const_add (Real.sqrt R)).pow 2).const_mul a).congr_deriv
      simp
      ring
    have hLine : HasDerivAt (fun s : ℝ => spectralConeRay s (σ * θ))
        (exp (I * ((σ * θ : ℝ) : ℂ))) (saddleJoinedRadius a Q R t) :=
      (Complex.ofRealCLM.hasDerivAt.mul_const _).congr_deriv (one_mul _)
    have hD : HasDerivWithinAt (fun s : ℝ => spectralConeRay (saddleJoinedRadius a Q R s) (σ * θ))
        (((2 * a * (Real.sqrt R + (t - Q)) : ℝ) : ℂ) * exp (I * ((σ * θ : ℝ) : ℂ)))
        (Ici t) t := (hLine.scomp t hRadius).hasDerivWithinAt
    rw [saddleJoinedVelocity, ite_eq_right ht]
    apply hD.congr
    · exact fun s hs => saddleJoinedPath_eq_ray hR hJoin hσ ((le_of_not_gt ht).trans hs)
    · exact saddleJoinedPath_eq_ray hR hJoin hσ (le_of_not_gt ht)

/-- The original velocity grows at most linearly in the joined tail coordinate. -/
theorem saddleJoinedVelocity_bound {a Q θ R σ t : ℝ} (ha : 0 < a) (hQ : 0 ≤ Q) (ht : 1 ≤ t)
    (hσ : σ = 1 ∨ σ = -1) :
    ‖saddleJoinedVelocity a Q θ R σ t‖ ≤ max 180 (2 * (Real.sqrt R + 1)) * a * t := by
  have hAbs : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have ht₀ : 0 ≤ t := zero_le_one.trans ht
  have hAt : 0 ≤ a * t := by positivity
  by_cases h : t < Q
  · rw [saddleJoinedVelocity, ite_eq_left h, norm_mul, norm_real, Real.norm_eq_abs,
      abs_neg, hAbs, one_mul]
    have h := saddleContourDeriv_bound ha (-σ * t)
    rw [abs_mul, abs_neg, hAbs, one_mul, abs_of_nonneg ht₀] at h
    refine h.trans ?_
    have h₁ := mul_le_mul_of_nonneg_left (show t + 1 ≤ 2 * t by linarith) (show 0 ≤ 90 * a by positivity)
    have h₂ := mul_le_mul_of_nonneg_right (le_max_left (180 : ℝ) (2 * (Real.sqrt R + 1))) hAt
    nlinarith only [h₁, h₂]
  · let u := Real.sqrt R + (t - Q)
    have hU₀ : 0 ≤ u := by dsimp [u]; positivity [sub_nonneg.mpr (le_of_not_gt h)]
    have hU : u ≤ (Real.sqrt R + 1) * t := by
      have hp := mul_le_mul_of_nonneg_left ht (Real.sqrt_nonneg R)
      dsimp only [u]
      linarith only [hQ, hp, show (Real.sqrt R + 1) * t = Real.sqrt R * t + t by ring]
    rw [saddleJoinedVelocity, ite_eq_right h, norm_mul, norm_real, Real.norm_eq_abs,
      abs_of_nonneg (show 0 ≤ 2 * a * u by positivity), norm_exp, show (I * ((σ * θ : ℝ) : ℂ)).re = 0 by simp,
      Real.exp_zero, mul_one]
    have h₁ := mul_le_mul_of_nonneg_left hU (show 0 ≤ 2 * a by positivity)
    have h₂ := mul_le_mul_of_nonneg_right (le_max_right (180 : ℝ) (2 * (Real.sqrt R + 1))) hAt
    nlinarith only [h₁, h₂]

end WP.Analysis.PainleveKapaevSaddleActual
