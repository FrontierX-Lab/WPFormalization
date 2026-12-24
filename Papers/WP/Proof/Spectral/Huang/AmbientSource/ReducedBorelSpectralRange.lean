import Papers.WP.Proof.Spectral.Huang.AmbientSource.SpectralWeightedApproximation
import Papers.WP.Proof.Spectral.Huang.AmbientSource.ResolventSpectralParseval

/-! The actual isometric coefficient transform has closed range, and the
range reduces every bounded Borel function of the resolvent coordinate. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.AmbientSpectral
open MeasureTheory Set Polynomial
open scoped ENNReal NNReal

variable {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [MeasurableSpace Ω] (ν : Measure Ω) (R : H →L[ℂ] H) (J : H →ₗᵢ[ℂ] Lp ℂ 2 ν)
local notation "I" => Icc (0 : ℝ) 1

variable (s : Ω → I) (hs : Measurable s)
  (hR : ∀ x : H, ((J (R x) : Lp ℂ 2 ν) : Ω → ℂ) =ᵐ[ν]
    fun t => ((s t).val : ℂ) * J x t)
  (f : I → ℝ) (hf : Measurable f) (D : ℝ≥0) (hD : ∀ t, |f t| ≤ D)

local notation "B" => boundedSpectralL2Multiplier ν (f ∘ s) (hf.comp hs) D
  (ae_of_all ν fun t => hD (s t))
local notation "V" => compressedSpectralL2Multiplier ν (f ∘ s) (hf.comp hs) D
  (ae_of_all ν fun t => hD (s t)) J

include hR in
theorem bounded_spectral_multiplier_preserves_range (v : H) :
    B (J v) ∈ Set.range J := by
  have hClosed : IsClosed (Set.range J) := J.isometry.isClosedEmbedding.isClosed_range
  rw [← hClosed.closure_eq]
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨q,hq⟩ := boundedSpectralL2Multiplier_approx_polynomial ν s hs (J v) f hf D hD ε hε
  let p := Polynomial.toContinuousMapOnAlgHom I q
  let Bq := boundedSpectralL2Multiplier ν (p ∘ s) (p.continuous.measurable.comp hs) ‖p‖₊
    (ae_of_all ν fun t => p.norm_coe_le_norm (s t))
  have hQ : Bq (J v) = J (aeval R q v) := by
    apply Lp.ext
    refine (boundedSpectralL2Multiplier_ae ν (p ∘ s) (p.continuous.measurable.comp hs) ‖p‖₊
      (ae_of_all ν fun t => p.norm_coe_le_norm (s t)) (J v)).trans ?_
    exact (spectral_polynomial_intertwining ν R J (fun t => (s t).val) hR q v).symm
  exact ⟨J (aeval R q v), ⟨_,rfl⟩, by simpa only [dist_eq_norm, ← hQ] using hq⟩

include hR in
/-- Multiplication by a bounded Borel scalar intertwines the physical
operator and its coefficient transform exactly. -/
theorem compressed_borel_multiplier_intertwines (v : H) :
    J (V v) = B (J v) := by
  obtain ⟨w,hw⟩ := bounded_spectral_multiplier_preserves_range ν R J s hs hR f hf D hD v
  have hAdj : J.toContinuousLinearMap.adjoint (J w) = w :=
    congrArg (fun T : H →L[ℂ] H => T w) J.adjoint_comp_self
  change J (J.toContinuousLinearMap.adjoint (B (J v))) = _
  rw [← hw,hAdj]

include hs hR in
/-- When the endpoint fixed space is one-dimensional, its normalized
rank-one projection is the coefficient indicator of that endpoint. -/
theorem spectral_coefficients_rankOne_of_fixed_space
    (c : H) (hc : ‖c‖ = 1) (hFixed : ∀ v : H, R v = v ↔ ∃ a : ℂ, v = a • c)
    (v : H) :
    ((J (InnerProductSpace.rankOne ℂ c c v) : Lp ℂ 2 ν) : Ω → ℂ) =ᵐ[ν]
      fun t => (if (s t).val = 1 then J v t else 0) := by
  let f : I → ℝ := fun x => if x.val = 1 then 1 else 0
  have hf : Measurable f := Measurable.ite
    (measurableSet_eq_fun measurable_subtype_coe measurable_const) measurable_const measurable_const
  have hF (x : I) : |f x| ≤ (1 : ℝ≥0) := by
    change |if x.val = 1 then (1 : ℝ) else 0| ≤ (1 : ℝ)
    split <;> norm_num
  let mulCoeff := boundedSpectralL2Multiplier ν (f ∘ s) (hf.comp hs) 1
    (ae_of_all ν fun t => hF (s t))
  let P := compressedSpectralL2Multiplier ν (f ∘ s) (hf.comp hs) 1
    (ae_of_all ν fun t => hF (s t)) J
  have hP (w : H) : ((J (P w) : Lp ℂ 2 ν) : Ω → ℂ) =ᵐ[ν]
      fun t => if (s t).val = 1 then J w t else 0 := by
    have hJ : J (P w) = mulCoeff (J w) :=
      compressed_borel_multiplier_intertwines ν R J s hs hR f hf 1 hF w
    rw [hJ]
    filter_upwards [boundedSpectralL2Multiplier_ae ν (f ∘ s) (hf.comp hs) 1
      (ae_of_all ν fun t => hF (s t)) (J w)] with t ht
    change mulCoeff (J w) t = (f (s t) : ℂ) * J w t at ht
    rw [ht]
    by_cases ht : (s t).val = 1
    · have hf₁ : f (s t) = 1 := ite_eq_left ht
      simp only [hf₁, Complex.ofReal_one, one_mul, ite_eq_left ht]
    · have hf₀ : f (s t) = 0 := ite_eq_right ht
      simp only [hf₀, Complex.ofReal_zero, zero_mul, ite_eq_right ht]
  have hPV : R (P v) = P v := by
    apply J.injective
    apply Lp.ext
    filter_upwards [hR (P v),hP v] with t hR₀ hP₀
    rw [hR₀,hP₀]
    by_cases ht : (s t).val = 1 <;> simp [ht]
  have hRc : R c = c := (hFixed c).2 ⟨1,(one_smul ℂ c).symm⟩
  have hcCoeff := hR c
  rw [hRc] at hcCoeff
  have hInner : inner ℂ c (P v) = inner ℂ c v := by
    rw [← J.inner_map_map c (P v), ← J.inner_map_map c v, L2.inner_def, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hP v,hcCoeff] with t ht hCt
    rw [RCLike.inner_apply,RCLike.inner_apply,ht]
    by_cases hs₀ : (s t).val = 1
    · simp only [ite_eq_left hs₀]
    · have h0 : J c t = 0 := by
        by_contra hne
        apply hs₀
        apply Complex.ofReal_injective
        have h := mul_right_cancel₀ hne (hCt.symm.trans (one_mul _).symm)
        simpa only [Complex.ofReal_one] using h
      simp only [ite_eq_right hs₀,h0,map_zero,mul_zero]
  obtain ⟨a,ha⟩ := (hFixed (P v)).1 hPV
  have hNorm : inner ℂ c c = 1 := by simp [inner_self_eq_norm_sq_to_K,hc]
  have hA : inner ℂ c v = a := by
    rw [← hInner,ha,inner_smul_right,hNorm,mul_one]
  rw [InnerProductSpace.rankOne_apply,hA,← ha]
  exact hP v

include hs hR in
/-- A closed resolvent eigenspace projection is the exact singleton
projection in the same isometric coefficient transform. -/
theorem spectral_coefficients_starProjection_of_eigenspace
    (a : ℝ) (K : Submodule ℂ H) [K.HasOrthogonalProjection]
    (hK : ∀ w : H, w ∈ K ↔ R w = (a : ℂ) • w) (v : H) :
    ((J (K.starProjection v) : Lp ℂ 2 ν) : Ω → ℂ) =ᵐ[ν]
      fun t => if (s t).val = a then J v t else 0 := by
  let f : I → ℝ := fun x => if x.val = a then 1 else 0
  have hf : Measurable f := Measurable.ite
    (measurableSet_eq_fun measurable_subtype_coe measurable_const) measurable_const measurable_const
  have hF (x : I) : |f x| ≤ (1 : ℝ≥0) := by
    change |if x.val = a then (1 : ℝ) else 0| ≤ (1 : ℝ)
    split <;> norm_num
  let mulCoeff := boundedSpectralL2Multiplier ν (f ∘ s) (hf.comp hs) 1
    (ae_of_all ν fun t => hF (s t))
  let P := compressedSpectralL2Multiplier ν (f ∘ s) (hf.comp hs) 1
    (ae_of_all ν fun t => hF (s t)) J
  have hP (w : H) : ((J (P w) : Lp ℂ 2 ν) : Ω → ℂ) =ᵐ[ν]
      fun t => if (s t).val = a then J w t else 0 := by
    have hJ : J (P w) = mulCoeff (J w) :=
      compressed_borel_multiplier_intertwines ν R J s hs hR f hf 1 hF w
    rw [hJ]
    filter_upwards [boundedSpectralL2Multiplier_ae ν (f ∘ s) (hf.comp hs) 1
      (ae_of_all ν fun t => hF (s t)) (J w)] with t ht
    change mulCoeff (J w) t = (f (s t) : ℂ) * J w t at ht
    rw [ht]
    by_cases ht : (s t).val = a
    · have hf₁ : f (s t) = 1 := ite_eq_left ht
      simp only [hf₁, Complex.ofReal_one, one_mul, ite_eq_left ht]
    · have hf₀ : f (s t) = 0 := ite_eq_right ht
      simp only [hf₀, Complex.ofReal_zero, zero_mul, ite_eq_right ht]
  have hPV : R (P v) = (a : ℂ) • P v := by
    apply J.injective
    rw [J.map_smul]
    apply Lp.ext
    filter_upwards [hR (P v),hP v,Lp.coeFn_smul (a : ℂ) (J (P v))] with t hR₀ hP₀ hScale
    change J (R (P v)) t = ((a : ℂ) • J (P v) : Lp ℂ 2 ν) t
    rw [hR₀,hScale]
    change ((s t).val : ℂ) * J (P v) t = (a : ℂ) * J (P v) t
    rw [hP₀]
    by_cases ht : (s t).val = a
    · rw [ht, ite_eq_left rfl]
    · simp only [ite_eq_right ht,mul_zero]
  have hInner (w : H) (hw : w ∈ K) : inner ℂ w (P v) = inner ℂ w v := by
    have hwR := hR w
    rw [(hK w).1 hw,J.map_smul] at hwR
    rw [← J.inner_map_map w (P v), ← J.inner_map_map w v, L2.inner_def, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hP v,hwR,Lp.coeFn_smul (a : ℂ) (J w)] with t hPt hWt hScale
    rw [RCLike.inner_apply,RCLike.inner_apply,hPt]
    by_cases ht : (s t).val = a
    · rw [ite_eq_left ht]
    · have h0 : J w t = 0 := by
        by_contra hne
        apply ht
        apply Complex.ofReal_injective
        rw [hScale] at hWt
        exact (mul_right_cancel₀ hne hWt).symm
      simp only [ite_eq_right ht,h0,map_zero,mul_zero]
  have hEqual : K.starProjection v = P v := by
    refine K.eq_starProjection_of_mem_of_inner_eq_zero ((hK _).2 hPV) ?_
    intro w hw
    rw [inner_eq_zero_symm,inner_sub_right,hInner w hw,sub_self]
  rw [hEqual]
  exact hP v

end WP.V5.AmbientSpectral
