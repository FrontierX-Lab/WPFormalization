import Papers.WP.Proof.Spectral.Huang.WeakPositiveKernel
import Papers.WP.Proof.Spectral.Huang.Sublinear.FixedCarrierBoundary

/-! The weak carrier formula determines the Euler cutoff almost everywhere. -/

noncomputable section
set_option autoImplicit false
universe u v w
namespace WP.V5.Spectral.RecordsProof
open WP WP.External RetainedProof MeasureTheory Finset Real

private theorem filling_abs {h a k : ℕ} {x : Fin k → ℝ}
    (S : HuangBorderedSurface.{u, w} h a k x) (f : ℝ → ℝ) (T : ℝ) :
    |huangFillingOrbital S f T| ≤ huangFillingOrbital S (fun u => |f u|) T := by
  classical
  unfold huangFillingOrbital
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro γ _
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro ν _
  have hγ : 0 < S.model.curves.length γ := (S.model.curves.representative γ).period_pos
  have hs : 0 ≤ sinh ((ν : ℝ) * S.model.curves.length γ / 2) :=
    sinh_nonneg_iff.mpr (by positivity)
  rw [abs_div, abs_mul, abs_of_pos hγ, abs_of_nonneg hs]

variable {P : PsiTheory} (G : WeilPeterssonGeometry.{u, v} P)
    (H : HyperbolicCurveGeometry.{u, v, w} G) (A : HuangCarrierGeometry G H)
    {h a k : ℕ} (hs : Stable h (a + k)) (hk : 1 ≤ k) (p : CarrierPattern k)
    (f : ℝ → ℝ) (T B : ℝ) (hf : HuangTest f T B)

include hf in
private theorem abs_test : HuangTest (fun u => |f u|) T B := by
  exact ⟨hf.1, hf.2.1, hf.2.2.1.abs, fun u => congrArg abs (hf.2.2.2.1 u),
    fun u => by simpa only [abs_abs] using hf.2.2.2.2.1 u,
    fun u hu => by simp only [hf.2.2.2.2.2 u hu, abs_zero]⟩

include hf hk in
private theorem edge_abs (y : p.Edge → ℝ) :
    |edgeFibre A h a k hs p f T y| ≤ edgeFibre A h a k hs p (fun u => |f u|) T y := by
  unfold edgeFibre huangCarrierFibre
  split_ifs with hx
  · rw [abs_div, abs_of_nonneg (show 0 ≤ wpVolume G h (a + k) _ from ENNReal.toReal_nonneg)]
    apply div_le_div_of_nonneg_right _ ENNReal.toReal_nonneg
    exact abs_integral_le_integral_abs.trans
      (integral_mono (A.fibre_integrable h a k hs hk _ hx f T B hf).abs
        (A.fibre_integrable h a k hs hk _ hx _ T B (abs_test f T B hf))
        (fun _ => filling_abs _ f T))
  · simp

include hf hk in
private theorem weighted_kernel_integrable (g n : ℕ) :
    Integrable (fun y => edgeFibre A h a k hs p f T y *
      actualCarrierKernel G p g n h a (p.slotLengths y)) volume := by
  let W := ∑ q : ComplementaryAllocation p g n h a, q.labeledWeight G
  have hW : 0 ≤ W := sum_nonneg fun q _ => q.labeledWeight_nonneg G
  let M := (1 + 2 * T) ^ k * exp (2 * T) * W
  have ht := hf.1
  have hM : 0 ≤ M := by unfold M; positivity
  rw [fibre_weight_clamp A h a k hs p f T (actualCarrierKernel G p g n h a)]
  obtain ⟨_, _, hweighted⟩ := actual_weighted_fibre_integrable A
  refine (hweighted h a k hs hk p f T B M hf hM _
    (actual_carrier_kernel_comp_measurable G p _ (clampedSlots_continuous p).measurable
      (clampedSlots_nonneg p) g n h a hs) ?_).1
  intro y hy
  rw [clampedSlots_eq p y hy.1]
  have hx : ∀ i, 0 ≤ p.slotLengths y i := fun i => (p.slotLengths_positive y hy.1 i).le
  have hΛ : 0 ≤ ∑ i, p.slotLengths y i := sum_nonneg (fun i _ => hx i)
  have hh := actualCarrierKernel_le_cuspWeight (G := G) p g n h a (p.slotLengths y) hk hs hx
  rw [abs_of_nonneg hh.1]
  apply hh.2.trans
  unfold M W
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (pow_le_pow_left₀ (by linarith) (by linarith [hy.2]) _)
      (exp_le_exp.mpr hy.2) (exp_pos _).le (pow_nonneg (by linarith [hy.2]) _)) hW

include hf hk in
theorem edge_fibre_above_support_ae (hm : 2 * T / Real.pi < (carrierComplexity h a k : ℝ)) :
    edgeFibre A h a k hs p f T =ᵐ[volume] 0 := by
  obtain ⟨g, n, hg, hgn, hK⟩ := positive_kernel_witness G p hs hk
  let F (u : ℝ) := |f u|
  let K (y : p.Edge → ℝ) := actualCarrierKernel G p g n h a (p.slotLengths y)
  let U (y : p.Edge → ℝ) := edgeFibre A h a k hs p F T y * K y
  have hF := abs_test f T B hf
  have hi : Integrable U volume := weighted_kernel_integrable G H A hs hk p F T B hF g n
  have h0 : (∫ y, U y) = 0 := by
    have hz (y : p.Edge → ℝ) (hy : y ∉ {y : p.Edge → ℝ | ∀ e, 0 < y e}) : U y = 0 := by
      unfold U
      rw [edge_fibre_zero_nonpositive A h a k hs p F T y hy, zero_mul]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
    exact integrated_pattern_above_support G H A hg h a k hs hk hF
      (fun _ => abs_nonneg _) hm hgn p
  have hn (y : p.Edge → ℝ) : 0 ≤ U y := by
    by_cases hp : ∀ e, 0 < y e
    · exact mul_nonneg ((abs_nonneg _).trans (edge_abs G H A hs hk p f T B hf y)) (hK y hp).le
    · unfold U
      rw [edge_fibre_zero_nonpositive A h a k hs p F T y hp, zero_mul]
  filter_upwards [(integral_eq_zero_iff_of_nonneg hn hi).mp h0] with y hy
  by_cases hp : ∀ e, 0 < y e
  · change edgeFibre A h a k hs p F T y * K y = 0 at hy
    have hz := (mul_eq_zero.mp hy).resolve_right (hK y hp).ne'
    exact abs_nonpos_iff.mp ((edge_abs G H A hs hk p f T B hf y).trans_eq hz)
  · exact edge_fibre_zero_nonpositive A h a k hs p f T y hp

end WP.V5.Spectral.RecordsProof
