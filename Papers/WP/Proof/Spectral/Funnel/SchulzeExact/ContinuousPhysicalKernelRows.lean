import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.L2CompactParameterContinuity
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.RectangularKernelSquareNorm

/-! A product-area dominated kernel family gives continuous genuine
rectangular operator rows in their square-summable topology. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Filter Set MeasureTheory
open scoped ENNReal lp Topology

namespace WP.V5.Spectral.SchulzeExact

/-- The operator norm is not used to infer square-summable row continuity.
The exact original product-kernel norm controls the true Hilbert–Schmidt
row distance across the family. -/
theorem exists_continuous_physical_kernel_rows
    {T X Y I : Type*} [TopologicalSpace T] [FirstCountableTopology T] [Countable I]
    [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure X) (ν : Measure Y)
    [SigmaFinite μ] [SigmaFinite ν] (e : HilbertBasis I ℂ (Lp ℂ 2 ν))
    (K : T → X × Y → ℂ) (hK : ∀ t, MemLp (K t) 2 (μ.prod ν))
    (hRows : ∀ t x, MemLp (fun y => star (K t (x,y))) 2 ν)
    (A : T → Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 μ)
    (hRead : ∀ t (f : Lp ℂ 2 ν), A t f =ᵐ[μ] fun x => ∫ y, K t (x,y) * f y ∂ν)
    (hPoint : ∀ t, ∀ᵐ z ∂μ.prod ν, ContinuousAt (fun p => K p z) t)
    (hDom : ∀ t : T, ∃ b : X × Y → ℝ, Integrable b (μ.prod ν) ∧
      ∀ᶠ p in 𝓝 t, ∀ᵐ z ∂μ.prod ν, ‖K p z-K t z‖^2 ≤ b z) :
    ∃ U : T → lp (fun _ : I => Lp ℂ 2 μ) 2, Continuous U ∧ ∀ t i, U t i = A t (e i) := by
  have hP (t : T) : Summable (fun i => ‖A t (e i)‖^2) :=
    (rectangular_original_kernel_square_norm μ ν e (K t) (hK t) (hRows t) (A t) (hRead t)).1
  let U (t : T) : lp (fun _ : I => Lp ℂ 2 μ) 2 := ⟨fun i => A t (e i),memℓp_gen (by
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using hP t)⟩
  let F (t : T) := (hK t).toLp (K t)
  refine ⟨U,continuous_iff_continuousAt.mpr ?_,fun _ _ => rfl⟩
  intro t₀
  obtain ⟨b,hb,hB⟩ := hDom t₀
  have hF : ContinuousAt F t₀ :=
    continuousAt_L2_of_dominated_square F K (fun t => (hK t).coeFn_toLp)
      (fun t => (hK t).aestronglyMeasurable) (hPoint t₀) b hb hB
  have hRowNorm (t : T) : ‖U t-U t₀‖^2 = ‖F t-F t₀‖^2 := by
    let K₀ (p : X × Y) := K t p-K t₀ p
    let B := A t - A t₀
    have hK₀ : MemLp K₀ 2 (μ.prod ν) := (hK t).sub (hK t₀)
    have hRow₀ (x : X) : MemLp (fun y => star (K₀ (x,y))) 2 ν := by
      simp only [K₀,star_sub]
      exact (hRows t x).sub (hRows t₀ x)
    have hInt (p : T) (x : X) (f : Lp ℂ 2 ν) : Integrable (fun y => K p (x,y) * f y) ν := by
      have hK' : MemLp (fun y => K p (x,y)) 2 ν := by
        have hStar : star (fun y => star (K p (x,y))) = (fun y => K p (x,y)) := by
          funext y
          exact star_star _
        simpa only [hStar] using (hRows p x).star
      exact hK'.integrable_mul (Lp.memLp f)
    have hB (f : Lp ℂ 2 ν) : B f =ᵐ[μ] fun x => ∫ y, K₀ (x,y) * f y ∂ν := by
      filter_upwards [hRead t f,hRead t₀ f,Lp.coeFn_sub (A t f) (A t₀ f)] with x hx hx₀ hSub
      change ((A t f-A t₀ f) x) = ∫ y, (K t (x,y)-K t₀ (x,y))*f y ∂ν
      rw [hSub,Pi.sub_apply,hx,hx₀]
      simp_rw [sub_mul]
      exact (integral_sub (hInt t x f) (hInt t₀ x f)).symm
    have hID := (rectangular_original_kernel_square_norm μ ν e K₀ hK₀ hRow₀ B hB).2
    have hL : ‖U t-U t₀‖^2 = ∑' i, ‖B (e i)‖^2 := by
      simpa only [U,B,ENNReal.toReal_ofNat,Real.rpow_two,lp.coeFn_sub,Pi.sub_apply,sub_apply]
        using lp.norm_rpow_eq_tsum (show 0 < (2 : ℝ≥0∞).toReal by norm_num) (U t-U t₀)
    exact hL.trans (hID.trans (norm_L2_sub_sq_eq_integral _ _ _ _
      (hK t).coeFn_toLp (hK t₀).coeFn_toLp).symm)
  have hDiff : ∀ t, ‖U t-U t₀‖ = ‖F t-F t₀‖ := fun t =>
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hRowNorm t)
  apply tendsto_iff_dist_tendsto_zero.mpr
  simpa only [dist_eq_norm,hDiff] using tendsto_iff_dist_tendsto_zero.mp hF.tendsto

end WP.V5.Spectral.SchulzeExact
