import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutJoint

/-! Length cutoffs commute with chart regularization and pushforward to moduli. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical

open ComplexEtale

variable {d : ℕ}
local notation "V" => RealModel d

namespace Surgery

open MeasureTheory Set

variable {κ X Q : Type} [Fintype κ] [MeasurableSpace X] [MeasurableSpace Q]
  {δ : ℕ → κ → ℝ}

theorem mask_l1 {ρ : Measure X} {μ : κ → X → ℝ} {v : X → ℝ} {u : ℕ → X → ℝ}
    (hμ : ∀ i, Measurable (μ i)) (hδ : ∀ i, Tendsto (fun n => δ n i) atTop (𝓝[>] (0 : ℝ)))
    (hv : Integrable v ρ) (hu : ∀ j, Integrable (u j) ρ)
    (hl : Tendsto (fun j => ∫ z, ‖u j z - v z‖ ∂ρ) atTop (𝓝 0)) (a : κ → ℝ) :
    Tendsto (fun n => ∫ x, mask a (δ n) μ x * u n x ∂ρ) atTop
      (𝓝 (∫ x in retained a μ, v x ∂ρ)) := by
  obtain ⟨B, _, h⟩ := mask_bound a μ
  have ht := hl.const_mul B
  rw [mul_zero] at ht
  have he : Tendsto (fun n => ∫ x, mask a (δ n) μ x * (u n x - v x) ∂ρ) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ ht
    filter_upwards with n
    rw [← integral_const_mul]
    refine (norm_integral_le_integral_norm _).trans (integral_mono
      (mask_integrable hμ ((hu n).sub hv) a _).norm (((hu n).sub hv).norm.const_mul B) ?_)
    intro x
    dsimp only
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (h _ _) (norm_nonneg _)
  have hm := he.add (mask_integral hμ hδ hv a)
  rw [zero_add] at hm
  refine hm.congr' (Eventually.of_forall fun n => ?_)
  have h₁ : Integrable (fun x => mask a (δ n) μ x * (u n x - v x)) ρ :=
    mask_integrable hμ ((hu n).sub hv) a _
  rw [← integral_add h₁ (mask_integrable hμ hv a (δ n))]
  apply integral_congr_ae
  filter_upwards with x
  simp [mul_sub]

theorem mask_measure {X : Type} [MeasureSpace X] {m : ℕ} {ν : Measure Q}
    {π : Fin m → X → Q} {v : Fin m → X → ℝ} {u : ℕ → Fin m → X → ℝ}
    (hπ : ∀ k, Measurable (π k)) (hv : ∀ k, Integrable (v k))
    (hn : ∀ k, 0 ≤ᵐ[volume] v k)
    (hm : ν = ∑ k, (volume.withDensity (fun z => ENNReal.ofReal (v k z))).map (π k))
    (hu : ∀ j k, Integrable (u j k))
    (hl : ∀ k, Tendsto (fun j => ∫ z, ‖u j k z - v k z‖) atTop (𝓝 0))
    {μ : κ → Q → ℝ} (hμ : ∀ i, Measurable (μ i))
    (hδ : ∀ i, Tendsto (fun n => δ n i) atTop (𝓝[>] (0 : ℝ))) (a : κ → ℝ) :
    Tendsto (fun j => ∑ k, ∫ z, mask a (δ j) μ (π k z) * u j k z) atTop
      (𝓝 (ν (retained a μ)).toReal) := by
  let S := retained a μ
  have hp (k : Fin m) : 0 ≤ ∫ z in π k ⁻¹' S, v k z :=
    integral_nonneg_of_ae (ae_restrict_of_ae (hn k))
  have hs := retained_measurable hμ a
  have he : ν S = ENNReal.ofReal (∑ k, ∫ z in π k ⁻¹' S, v k z) := by
    rw [hm, Measure.finsetSum_apply, ENNReal.ofReal_sum_of_nonneg (fun k _ => hp k)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Measure.map_apply (hπ k) hs, withDensity_apply _ (hπ k hs),
      ofReal_integral_eq_lintegral_ofReal (hv k).integrableOn (ae_restrict_of_ae (hn k))]
  rw [he, ENNReal.toReal_ofReal (Finset.sum_nonneg fun k _ => hp k)]
  exact tendsto_finsetSum _ fun k _ => mask_l1 (fun i => (hμ i).comp (hπ k)) hδ (hv k)
    (fun n => hu n k) (hl k) a

end Surgery

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical
