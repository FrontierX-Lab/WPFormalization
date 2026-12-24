import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualSaddleRecessiveVolterraBound

/-! Integrating the original ordered spectral column from its recessive endpoint. -/

noncomputable section
set_option autoImplicit false

namespace WP.Analysis.PainleveKapaevSaddleActual

open MeasureTheory Filter Set
open scoped Topology

/-- A right derivative with an integrable tail recovers the exact endpoint integral. -/
theorem saddle_recessive_endpoint_integral {f f' : ℝ → ℂ} {t : ℝ} {L : ℂ}
    (hC : ContinuousOn f (Ici t))
    (hD : ∀ s ∈ Ici t, HasDerivWithinAt f (f' s) (Ici s) s)
    (hInt : IntegrableOn f' (Ioi t)) (hLim : Tendsto f atTop (𝓝 L)) :
    f t = L - ∫ s : ℝ in Ioi t, f' s := by
  have hTail := intervalIntegral_tendsto_integral_Ioi t hInt tendsto_id
  have hOther : Tendsto (fun b : ℝ => ∫ s in t..b, f' s) atTop (𝓝 (L - f t)) := by
    apply (hLim.sub_const (f t)).congr'
    filter_upwards [eventually_ge_atTop t] with b hb
    symm
    apply intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hb
      (hC.mono fun _ hs => hs.1)
    · exact fun s hs => (hD s (mem_Ici.mpr hs.1.le)).mono Ioi_subset_Ici_self
    · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hb]
      exact hInt.mono_set fun _ hs => hs.1
  rw [tendsto_nhds_unique hTail hOther, sub_sub_cancel]

/-- Integrating the decaying component fixes the exponential kernel with the original signs. -/
theorem saddle_recessive_weighted_endpoint_integral {v F : ℝ → ℂ} {G G' : ℝ → ℂ} {t : ℝ}
    (hC : ContinuousOn v (Ici t)) (hGC : ContinuousOn G (Ici t))
    (hD : ∀ s ∈ Ici t, HasDerivWithinAt v (-2 * G' s * v s + F s) (Ici s) s)
    (hG : ∀ s ∈ Ici t, HasDerivWithinAt G (G' s) (Ici s) s)
    (hInt : IntegrableOn (fun s => Complex.exp (2 * (G s - G t)) * F s) (Ioi t))
    (hLim : Tendsto (fun s => Complex.exp (2 * (G s - G t)) * v s) atTop (𝓝 0)) :
    v t = -(∫ s : ℝ in Ioi t, Complex.exp (2 * (G s - G t)) * F s) := by
  let e (s : ℝ) := Complex.exp (2 * (G s - G t))
  have heC : ContinuousOn e (Ici t) :=
    Complex.continuous_exp.comp_continuousOn ((hGC.sub continuousOn_const).const_mul 2)
  have hDeriv (s : ℝ) (hs : s ∈ Ici t) :
      HasDerivWithinAt (fun x => e x * v x) (e s * F s) (Ici s) s := by
    have hA := ((hG s hs).sub_const (G t)).const_mul 2
    have hE := (Complex.hasDerivAt_exp (2 * (G s - G t))).comp_hasDerivWithinAt s hA
    apply (hE.mul (hD s hs)).congr_deriv
    change Complex.exp (2 * (G s - G t)) * (2 * G' s) * v s +
      Complex.exp (2 * (G s - G t)) * (-2 * G' s * v s + F s) = _
    dsimp only [e]
    ring
  have h := saddle_recessive_endpoint_integral (heC.mul hC) hDeriv hInt hLim
  change e t * v t = _ at h
  simpa only [e, sub_self, mul_zero, Complex.exp_zero, one_mul, zero_sub] using h

end WP.Analysis.PainleveKapaevSaddleActual
