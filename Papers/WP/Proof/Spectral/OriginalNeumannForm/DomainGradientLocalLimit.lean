import Papers.WP.Proof.Spectral.OriginalNeumannForm.DomainGradientPointwise

/-! The actual normalized weak gradient limits give strong local limits of
both literal Euclidean derivatives on the interior of the domain. -/

noncomputable section
set_option autoImplicit false

open Filter MeasureTheory Set Metric
open scoped UpperHalfPlane MatrixGroups ENNReal Topology

namespace WP.V5.Spectral.OriginalNeumannForm

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.FermiCollar.ClassicalTargets
open WP.V5.Spectral.OriginalWeakForm

private theorem cauchySeq_of_square_bound {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    (u : ℕ → E) (v : ℕ → F) (N : ℕ) (hv : CauchySeq v)
    (h : ∀ m n, ‖u m - u n‖ ^ 2 ≤ (N : ℝ) * ‖v m - v n‖ ^ 2) : CauchySeq u := by
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  let δ := ε / (1 + (N : ℝ))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hd : (N : ℝ) * δ ^ 2 ≤ ε ^ 2 := by
    dsimp only [δ]
    rw [div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    have hN : (0 : ℝ) ≤ N := by positivity
    nlinarith [mul_nonneg (sq_nonneg ε) (sq_nonneg (N : ℝ)), mul_nonneg (sq_nonneg ε) hN]
  obtain ⟨k,hk⟩ := Metric.cauchySeq_iff.mp hv δ hδ
  refine ⟨k, fun m hm n hn => ?_⟩
  have hh := hk m hm n hn
  rw [dist_eq_norm] at hh ⊢
  apply (sq_lt_sq₀ (norm_nonneg _) hε.le).mp
  by_cases h0 : N = 0
  · have hmN := h m n
    simp only [h0, Nat.cast_zero, zero_mul] at hmN
    exact hmN.trans_lt (sq_pos_of_pos hε)
  · exact (h m n).trans_lt ((mul_lt_mul_of_pos_left ((sq_lt_sq₀ (norm_nonneg _) hδ.le).mpr hh)
      (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0))).trans_le hd)

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (C : Set ℍ)
  (hI : (interior C).Nonempty)

set_option maxHeartbeats 1500000 in
/-- Pass from strong fundamental-piece `L²` and pointwise upstairs convergence
of normalized weak gradients to strong convergence of the actual local weak derivatives. -/
theorem domainGradientComponent_localL2Tendsto (hInv : Invariant Γ C) (hc : IsClosed C)
    (hgeo : LocallyGeodesicBoundary C) (u : ℕ → Space Γ C → ℂ) (gx gy : ℕ → Plane → ℂ)
    (hW : ∀ n, WeakGradientOn (planeInterior C) (domainPlaneLift Γ C hI (u n)) (gx n) (gy n))
    (hL : ∀ n, MemLp (normalizedWeakGradient (gx n) (gy n)) 2 (domainGradientMeasure Γ C))
    (hT : CauchySeq (fun n => (hL n).toLp (normalizedWeakGradient (gx n) (gy n))))
    (v : ℍ → GradientPair)
    (hv : ∀ᵐ z : ℍ ∂volume, z ∈ C → Tendsto (fun n => normalizedWeakGradient (gx n) (gy n) z) atTop (𝓝 (v z)))
    (j : Fin 2) : LocalL2Tendsto (planeInterior C) (fun n => domainGradientComponent (gx n) (gy n) j)
      (planeGradientComponent v j) := by
  intro K hK hKI
  let X (n : ℕ) := domainGradientComponent (gx n) (gy n) j
  let W (n : ℕ) := normalizedWeakGradient (gx n) (gy n)
  have hE (n : ℕ) : domainGradientEnergy Γ C (gx n) (gy n) = ENNReal.ofReal (‖(hL n).toLp (W n)‖ ^ 2) := by
    rw [domainGradientEnergy_eq_lintegral Γ C, lintegral_norm_sq_eq (hL n)]
  let hX (n : ℕ) : MemLp (X n) 2 (volume.restrict K) :=
    domainGradientComponent_memLp_compact Γ C hI hInv hc hgeo hK hKI (hW n)
      (hE n ▸ ENNReal.ofReal_lt_top) j
  obtain ⟨N,hN⟩ := domainGradientComponent_compact_bound Γ C hI hInv hc hgeo hK hKI
  have hL2 (m n : ℕ) : ‖(hX m).toLp (X m) - (hX n).toLp (X n)‖ ^ 2 ≤
      (N : ℝ) * ‖(hL m).toLp (W m) - (hL n).toLp (W n)‖ ^ 2 := by
    have hb := hN (u m - u n) (gx m - gx n) (gy m - gy n) j
      (domainWeakGradient_sub Γ C hI (hW m) (hW n))
    have he : domainGradientComponent (gx m - gx n) (gy m - gy n) j = X m - X n := by
      fin_cases j <;> rfl
    rw [he, domainGradientEnergy_eq_lintegral Γ C, normalizedWeakGradient_sub] at hb
    change (∫⁻ p, ENNReal.ofReal (‖(X m - X n) p‖ ^ 2) ∂volume.restrict K) ≤
      (N : ℝ≥0∞) * ∫⁻ z, ENNReal.ofReal (‖(W m - W n) z‖ ^ 2) ∂domainGradientMeasure Γ C at hb
    rw [lintegral_norm_sq_eq ((hX m).sub (hX n)),
      lintegral_norm_sq_eq ((hL m).sub (hL n)), MemLp.toLp_sub, MemLp.toLp_sub] at hb
    have hn := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top) hb
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (sq_nonneg _)] using hn
  have hC := cauchySeq_of_square_bound (fun n => (hX n).toLp (X n)) (fun n => (hL n).toLp (W n)) N hT hL2
  have hAE : ∀ᵐ p ∂volume.restrict (planeInterior C),
      Tendsto (fun n => X n p) atTop (𝓝 (planeGradientComponent v j p)) := by
    apply plane_restrict_ae_of_upperHalfPlane_ae (planeInterior_isOpen C).measurableSet (fun _ hp => hp.1)
    filter_upwards [hv] with z hz hzI
    have h := (((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℂ) j).const_smul (z.im⁻¹ : ℝ)).tendsto
      (v z)).comp (hz (interior_subset hzI.2))
    change Tendsto (fun n => z.im⁻¹ • W n z j) atTop (𝓝 (z.im⁻¹ • v z j)) at h
    have hEq (n : ℕ) : z.im⁻¹ • W n z j = X n (planeCoordinates z) :=
      (planeGradientComponent_coordinates (W n) j z).symm.trans
        (domainGradientComponent_normalized (gx n) (gy n) j z)
    simp_rw [hEq] at h
    rw [← planeGradientComponent_coordinates] at h
    exact h
  refine ⟨hX, memLp_and_tendsto_toLp_of_cauchy_ae (planeGradientComponent v j) X hX hC ?_⟩
  exact (Measure.absolutelyContinuous_of_le (Measure.restrict_mono hKI le_rfl)).ae_le hAE

end WP.V5.Spectral.OriginalNeumannForm
