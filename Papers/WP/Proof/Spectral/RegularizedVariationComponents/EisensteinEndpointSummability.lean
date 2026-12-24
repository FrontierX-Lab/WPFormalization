import Papers.WP.Proof.Spectral.RegularizedVariationComponents.EisensteinRealBounds
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Meromorphic.Order

/-! The original coset sums at the boundary of the half-plane of absolute
convergence. A vanishing endpoint residue gives summability at one. -/

noncomputable section
set_option autoImplicit false
set_option warningAsError true
open scoped MatrixGroups UpperHalfPlane Topology ENNReal BigOperators

namespace WP.V5.Stage1.RegularizedHeat.ResidualEndpoint

open Set Filter MeasureTheory WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving
open WP.V5.Stage1.RegularizedHeat.SourceProposal

set_option maxHeartbeats 650000 in
-- A meromorphic function with zero residue at the possible simple pole has a finite right limit.
private theorem finite_limit_of_zero_residue (f : ℂ → ℂ) (hf : MeromorphicAt f 1)
    (h : Tendsto (fun z : ℂ => (z-1)*f z) (𝓝[≠] (1 : ℂ)) (𝓝 0)) :
    ∃ L, Tendsto f (𝓝[≠] (1 : ℂ)) (𝓝 L) := by
  have hz : MeromorphicAt (fun z : ℂ => z-1) 1 := by fun_prop
  have ho := (tendsto_zero_iff_meromorphicOrderAt_pos (hz.mul hf)).mp h
  change 0 < meromorphicOrderAt (fun z : ℂ => (z-1)*f z) 1 at ho
  rw [fun_meromorphicOrderAt_mul hz hf,meromorphicOrderAt_id_sub_const] at ho
  apply (tendsto_nhds_iff_meromorphicOrderAt_nonneg hf).mpr
  by_contra hn
  have hNeg := lt_of_not_ge hn
  obtain ⟨k,hk⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt (hNeg.trans_le le_top))
  have hki : k < 0 := WithTop.coe_lt_coe.mp (by rw [hk,WithTop.coe_zero]; exact hNeg)
  have hkp : 0 < 1+k := WithTop.coe_lt_coe.mp (by
    rw [WithTop.coe_add,hk,WithTop.coe_one,WithTop.coe_zero]
    exact ho)
  omega

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (C : Cusps.CuspAtlas Γ) (E : Fin C.count → ℂ → ActualPDE.Surface Γ → ℂ)

private theorem real_power_tendsto_one (y : ℝ) (hy : 0 < y) :
    Tendsto (fun t : ℝ => y ^ t) (𝓝[>] (1 : ℝ)) (𝓝 y) := by
  have h : Continuous (fun t : ℝ => y ^ t) :=
    Real.continuous_const_rpow hy.ne'
  simpa only [Real.rpow_one] using
    (h.continuousAt (x := (1 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds

set_option maxHeartbeats 650000 in
-- The endpoint limit controls every finite sum of the original cusp heights.
/-- If the actual residue vanishes almost everywhere, positivity of every
height term bounds all finite partial sums on the endpoint. The same
bound transports to any other fixed lift by physical height distortion. -/
theorem actual_coset_height_summable_of_zero_residue
    (hE : EisensteinIdentification Γ C E) (a : Fin C.count)
    (h0 : ∀ᵐ x ∂ActualPDE.surfaceArea Γ,
      Tendsto (fun s : ℂ => (s-1)*E a s x) (𝓝[≠] (1 : ℂ)) (𝓝 0))
    (z : ℍ) : Summable (eisensteinCosetHeight Γ C a z) := by
  have hμ : ActualPDE.surfaceArea Γ ≠ 0 := by
    intro h
    exact (CompleteFiniteType.actual_area_positive Γ).ne'
      (show ActualPDE.surfaceArea Γ univ = 0 by simp [h])
  let : NeBot (ae (ActualPDE.surfaceArea Γ)) := ae_neBot.2 hμ
  obtain ⟨x,hx⟩ := h0.exists
  obtain ⟨w,rfl⟩ := OrbitSurface.projection_surjective Γ x
  have hM : MeromorphicAt (fun s => E a s (OrbitSurface.projection Γ w)) 1 :=
    (hE.2.1 a (OrbitSurface.projection Γ w) (mem_univ (1 : ℂ))).meromorphicAt
  obtain ⟨L,hL⟩ := finite_limit_of_zero_residue _ hM hx
  have hN : Tendsto (fun t : ℝ => ‖E a (t : ℂ) (OrbitSurface.projection Γ w)‖)
      (𝓝[>] (1 : ℝ)) (𝓝 ‖L‖) :=
    by simpa only [Function.comp_def] using (hL.comp ofReal_tendsto_right_one).norm
  let K := ‖L‖+1
  have hBd : ∀ᶠ t : ℝ in 𝓝[>] 1, ‖E a (t : ℂ) (OrbitSurface.projection Γ w)‖ < K :=
    hN.eventually (eventually_lt_nhds (by dsimp [K]; linarith))
  have hW : Summable (eisensteinCosetHeight Γ C a w) := by
    apply summable_of_sum_le (c := K) (fun q => (eisensteinCosetHeight_pos Γ C a w q).le)
    intro s
    have hLim : Tendsto (fun t : ℝ => ∑ q ∈ s, eisensteinCosetHeight Γ C a w q ^ t)
        (𝓝[>] (1 : ℝ)) (𝓝 (∑ q ∈ s, eisensteinCosetHeight Γ C a w q)) :=
      tendsto_finsetSum _ (fun q _ =>
        real_power_tendsto_one _ (eisensteinCosetHeight_pos Γ C a w q))
    apply le_of_tendsto hLim
    filter_upwards [self_mem_nhdsWithin,hBd] with t ht hK
    obtain ⟨hs,hS⟩ := realEisenstein_expansion Γ C E hE a t ht w
    have hNNE (q : CuspCosets Γ C a) : 0 ≤ eisensteinCosetHeight Γ C a w q ^ t :=
      Real.rpow_nonneg (eisensteinCosetHeight_pos Γ C a w q).le _
    rw [hS,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (tsum_nonneg hNNE)] at hK
    exact (hs.sum_le_tsum s (fun q _ => hNNE q)).trans hK.le
  have hSum : Summable (fun q => Real.exp (dist z w) * eisensteinCosetHeight Γ C a w q) :=
    hW.mul_left _
  exact hSum.of_nonneg_of_le (fun q => (eisensteinCosetHeight_pos Γ C a z q).le)
    (fun q => by simpa only [mul_comm] using eisensteinCosetHeight_le Γ C a z w q)

set_option maxHeartbeats 650000 in
-- The original Eisenstein series converges to the cusp-height sum at the right endpoint.
omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
/-- The real half-plane series has its literal height sum as endpoint
when that height sum is summable. Every term is dominated by its first
and second powers on the full right neighborhood. -/
theorem actual_eisenstein_right_limit_of_height_summable
    (hE : EisensteinIdentification Γ C E) (a : Fin C.count) (z : ℍ)
    (hs : Summable (eisensteinCosetHeight Γ C a z)) :
    Tendsto (fun t : ℝ => E a (t : ℂ) (OrbitSurface.projection Γ z)) (𝓝[>] (1 : ℝ))
      (𝓝 (Complex.ofReal (∑' q, eisensteinCosetHeight Γ C a z q))) := by
  let h := eisensteinCosetHeight Γ C a z
  have h₂ : Summable (fun q => h q ^ (2 : ℝ)) :=
    (realEisenstein_expansion Γ C E hE a 2 (by norm_num) z).1
  have hT : Tendsto (fun t : ℝ => ∑' q, h q ^ t) (𝓝[>] (1 : ℝ)) (𝓝 (∑' q, h q)) := by
    apply tendsto_tsum_of_dominated_convergence (hs.add h₂)
    · intro q
      exact real_power_tendsto_one _ (eisensteinCosetHeight_pos Γ C a z q)
    · have hSmall : ∀ᶠ t : ℝ in 𝓝[>] 1, t < 2 :=
        mem_nhdsWithin_of_mem_nhds (eventually_lt_nhds (show (1 : ℝ) < 2 by norm_num))
      filter_upwards [self_mem_nhdsWithin,hSmall] with t ht ht₂ q
      have hq : 0 < h q := eisensteinCosetHeight_pos Γ C a z q
      rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg hq.le _)]
      by_cases hr : h q ≤ 1
      · have hle : h q ^ t ≤ h q ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge hq hr ht.le
        rw [Real.rpow_one] at hle
        exact hle.trans (le_add_of_nonneg_right (Real.rpow_nonneg hq.le _))
      · exact (Real.rpow_le_rpow_of_exponent_le (le_of_not_ge hr) ht₂.le).trans
          (le_add_of_nonneg_left hq.le)
  have hL := (Complex.continuous_ofReal.continuousAt.tendsto.comp hT)
  apply hL.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (realEisenstein_expansion Γ C E hE a t ht z).2.symm

end WP.V5.Stage1.RegularizedHeat.ResidualEndpoint
