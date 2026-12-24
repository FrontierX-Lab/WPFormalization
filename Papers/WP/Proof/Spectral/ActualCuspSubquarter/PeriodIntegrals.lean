import Papers.WP.Proof.Geometry.ActualNeumannOuterCoefficients.ActualRadialCoefficientEnergy

/-! Horizontal period integrals can be differentiated and compared with
their square mass throughout the physical positive-height strip. -/

noncomputable section
set_option autoImplicit false

open Filter MeasureTheory Set
open scoped Topology

namespace WP.V5.Spectral.CuspRadialEnergy

open WP.V5.Stage1.FermiCollar

/-- The integral of a joint continuous profile over one physical angular
period is continuous at every sufficiently positive height. -/
theorem continuousOn_physical_periodIntegral
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : ℝ × ℝ → E) (hf : ContinuousOn f {p | 0 < p.2}) :
    ContinuousOn (fun y => ∫ x in (0 : ℝ)..1, f (x, y)) (Ici (1 : ℝ)) := by
  let g (y x : ℝ) := f (x, max y (1 / 2))
  have hg : Continuous g.uncurry :=
    hf.comp_continuous (continuous_snd.prodMk (continuous_fst.max continuous_const))
      (fun p => lt_of_lt_of_le (by norm_num) (le_max_right p.1 (1 / 2)))
  have hc := continuous_parametric_integral_of_continuous (μ := volume) hg
    (isCompact_Icc (a := (0 : ℝ)) (b := 1))
  refine hc.continuousOn.congr ?_
  intro y hy
  have he : max y (1 / 2) = y := max_eq_left ((by norm_num : (1 : ℝ) / 2 ≤ 1).trans hy)
  simp only [g, he, intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]

/-- The exact radial derivative of the mean is the period integral of the
same native radial derivative. Compactness supplies the local domination. -/
theorem hasDerivAt_physical_periodIntegral
    (f df : ℝ × ℝ → ℂ) (hf : ContinuousOn f {p | 0 < p.2})
    (hd : ContinuousOn df {p | 0 < p.2})
    (hDer : ∀ x y : ℝ, 0 < y → HasDerivAt (fun y => f (x,y)) (df (x,y)) y)
    (y : ℝ) (hy : 0 < y) :
    HasDerivAt (fun y => ∫ x in (0 : ℝ)..1, f (x, y))
      (∫ x in (0 : ℝ)..1, df (x,y)) y := by
  let D := Icc (0 : ℝ) 1 ×ˢ Icc (y / 2) (y + 1)
  have hD : IsCompact D := isCompact_Icc.prod isCompact_Icc
  have hSub : D ⊆ {p : ℝ × ℝ | 0 < p.2} := fun p hp =>
    (half_pos hy).trans_le hp.2.1
  obtain ⟨M, hM⟩ := hD.bddAbove_image (hd.mono hSub).norm
  have hC {g : ℝ × ℝ → ℂ} (hg : ContinuousOn g {p | 0 < p.2}) (t : ℝ) (ht : 0 < t) :
      Continuous (fun x => g (x,t)) := hg.comp_continuous
        (continuous_id.prodMk continuous_const) (fun _ => ht)
  have hNH : ∀ᶠ t in 𝓝 y, t ∈ Ioo (y / 2) (y + 1) :=
    Ioo_mem_nhds (by linarith) (lt_add_one y)
  have hT := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioc (0 : ℝ) 1)) (F := fun t x => f (x,t))
    (F' := fun t x => df (x,t)) (bound := fun _ => M) hNH
    (hNH.mono fun t ht => (hC hf t ((half_pos hy).trans ht.1)).aestronglyMeasurable)
    ((hC hf y hy).intervalIntegrable 0 1).1 (hC hd y hy).aestronglyMeasurable
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      intro t ht
      exact hM ⟨(x,t), ⟨⟨hx.1.le,hx.2⟩,⟨ht.1.le,ht.2.le⟩⟩, rfl⟩)
    (integrableOn_const (C := M) (by simp : (volume : Measure ℝ) (Ioc 0 1) ≠ ⊤))
    (Eventually.of_forall fun x t ht => hDer x t ((half_pos hy).trans ht.1))
  simpa only [intervalIntegral.integral_of_le zero_le_one] using hT.2

/-- The pure mean mode has square norm bounded by the physical slice mass. -/
theorem norm_sq_periodIntegral_le (f : ℝ → ℂ) (hf : Continuous f) :
    ‖∫ x in (0 : ℝ)..1, f x‖ ^ 2 ≤ ∫ x in (0 : ℝ)..1, ‖f x‖ ^ 2 := by
  have h := actualCircleCoefficients_bessel {0} f hf
  simpa [actualCircleCoefficient, circleMode] using h

/-- Vertical-first Fubini for one genuine half-open angular period. -/
theorem physical_periodIntegral_fubini {s : Set ℝ} {F : ℝ × ℝ → ℝ}
    (h : IntegrableOn F (Ico (0 : ℝ) 1 ×ˢ s) (volume.prod volume)) :
    IntegrableOn (fun y => ∫ x in (0 : ℝ)..1, F (x,y)) s volume ∧
      (∫ p in Ico (0 : ℝ) 1 ×ˢ s, F p ∂volume.prod volume) =
        ∫ y in s, ∫ x in (0 : ℝ)..1, F (x,y) := by
  have hI : Integrable F ((volume.restrict (Ico (0 : ℝ) 1)).prod (volume.restrict s)) := by
    rw [Measure.prod_restrict]
    exact h
  have hEq (y : ℝ) : (∫ x in Ico (0 : ℝ) 1, F (x,y)) = ∫ x in (0 : ℝ)..1, F (x,y) := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ico_eq_integral_Ioc]
  exact ⟨by simpa only [IntegrableOn, hEq] using hI.integral_prod_right,
    by simpa only [Measure.prod_restrict, hEq] using integral_prod_symm F hI⟩

end WP.V5.Spectral.CuspRadialEnergy
