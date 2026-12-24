import Papers.WP.Proof.Spectral.Dense.CuspPenalty.PhysicalCuspZeroTail
import Papers.WP.Proof.RandomGeometry.V5Dense.ActualDenseScaleCompletion

/-! The dense-scale convergence in Proposition R.1 using the exact integer
saddle of (18.3) and no persistence-window restriction. -/

noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory
open scoped Classical ENNReal Topology

namespace WP.V5.DenseGeometry
open WP WP.External WP.V5.DenseShifts WP.V5.DenseCapCount WP.V5.DensePositiveMoments
universe u v w z

/-- The genuine microscopic scale diverges and both error terms in (R.1)
vanish at that scale along every dense sequence. -/
theorem actual_cusp_zero_microscopic_scale (P : PsiTheory) (n : ℕ → ℕ)
    (hn : DenseGrowth n) :
    Tendsto (fun g => denseS P g (n g)) atTop atTop ∧
    Tendsto (fun g => (n g : ℝ)^2 / (Real.sqrt (g:ℝ) * denseS P g (n g)^3))
      atTop (𝓝 0) ∧
    Tendsto (fun g => 1 / (denseS P g (n g) * Real.sqrt (n g : ℝ)))
      atTop (𝓝 0) := by
  have hnRoot : Tendsto (fun g : ℕ => (n g : ℝ)/Real.sqrt g) atTop atTop := by
    apply tendsto_atTop_mono' atTop _ hn
    filter_upwards [eventually_ge_atTop (1:ℕ)] with g hg
    have hgR : (1:ℝ) ≤ g := by exact_mod_cast hg
    have hroot : Real.sqrt (g:ℝ) ≤ (g:ℝ) := Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hroot
  have hS := denseS_tendsto_atTop P n hnRoot
  have hnTop := (tendsto_natCast_atTop_atTop : Tendsto (fun k:ℕ => (k:ℝ)) atTop atTop).comp
    (dense_cusps_tendsto n hn)
  have hinvN : Tendsto (fun g : ℕ => (g:ℝ)/(n g:ℝ)) atTop (𝓝 0) := by
    apply hn.inv_tendsto_atTop.congr'
    exact Eventually.of_forall fun _ => inv_div _ _
  let f := fun g : ℕ => (n g : ℝ)^2 / (Real.sqrt (g:ℝ) * denseS P g (n g)^3)
  have hbound := hinvN.div ((actual_S_fourth_scale P n hn).pow 3)
    (pow_ne_zero 3 (pow_ne_zero 4 denseSLeadingConstant_pos.ne'))
  simp only [zero_div] at hbound
  have hf4 : Tendsto (fun g => (f g)^4) atTop (𝓝 0) := by
    apply hbound.congr'
    filter_upwards [eventually_ge_atTop (1:ℕ),(dense_cusps_tendsto n hn).eventually_ge_atTop 2]
      with g hg hng
    have hgR : (0:ℝ) < g := by exact_mod_cast (show 0<g by omega)
    have hnR : (0:ℝ) < n g := by exact_mod_cast (show 0<n g by omega)
    have hSR := (dense_parameters_positive P g (n g) hg hng).2.2.2.2
    have hsqrt : (Real.sqrt (g:ℝ))^4=(g:ℝ)^2 := by
      rw [show (Real.sqrt (g:ℝ))^4=((Real.sqrt (g:ℝ))^2)^2 by ring,Real.sq_sqrt hgR.le]
    simp only [f, Pi.div_apply, div_pow, mul_pow, hsqrt]
    field_simp [hgR.ne',hnR.ne',hSR.ne']
  have hroot := Real.continuous_sqrt.continuousAt.tendsto.comp
    (Real.continuous_sqrt.continuousAt.tendsto.comp hf4)
  simp only [Real.sqrt_zero] at hroot
  refine ⟨hS,hroot.congr' ?_,?_⟩
  · filter_upwards with g
    have hf : 0 ≤ f g := by
      dsimp only [f]
      exact div_nonneg (sq_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg (Real.sqrt_nonneg _) _))
    change Real.sqrt (Real.sqrt ((f g)^4))=f g
    rw [show (f g)^4=((f g)^2)^2 by ring,Real.sqrt_sq (sq_nonneg _),Real.sqrt_sq hf]
  · have hnSqrt := Real.tendsto_sqrt_atTop.comp hnTop
    have hprod := hS.inv_tendsto_atTop.mul hnSqrt.inv_tendsto_atTop
    rw [mul_zero] at hprod
    apply hprod.congr'
    exact Eventually.of_forall fun _ => by simp [one_div,mul_comm]

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (T : MulticurveTopology.{u,v,w,z} G H)

/-- The proved WP lower-tail estimate gives divergence in probability
on every original dense microscopic scale. -/
theorem actual_cusp_zero_scaled_probability_from_tail
    (η : ∀ g n, G.Moduli g n (fun _ => 0) → ℝ≥0∞)
    (hTail : ∃ C t₀ K : ℝ, 0 < C ∧ 0 < t₀ ∧ 0 < K ∧
      ∀ g n : ℕ, K ≤ (g:ℝ) → K*(g:ℝ) ≤ n → ∀ t : ℝ, 0 < t → t < t₀ →
        wpProbability G g n {X | η g n X ≤ ENNReal.ofReal t} ≤
          ENNReal.ofReal (C*((n:ℝ)^2/Real.sqrt (g:ℝ)*t^3+t/Real.sqrt (n:ℝ))))
    (n : ℕ → ℕ) (hn : DenseGrowth n) (L : ℝ) :
    Tendsto (fun g => wpProbability G g (n g)
      {X | ENNReal.ofReal (denseS P g (n g)) * η g (n g) X ≤ ENNReal.ofReal L}) atTop (𝓝 0) := by
  obtain ⟨C,t₀,K,hC,ht₀,hK,hprob⟩ := hTail
  obtain ⟨hS,h₁,h₂⟩ := actual_cusp_zero_microscopic_scale P n hn
  let M := max 1 L
  have hM : 0 < M := zero_lt_one.trans_le (le_max_left _ _)
  have ht : Tendsto (fun g => M/denseS P g (n g)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, Pi.inv_apply, mul_zero] using hS.inv_tendsto_atTop.const_mul M
  have hbound := ((h₁.const_mul (M^3)).add (h₂.const_mul M)).const_mul C
  simp only [mul_zero, zero_add] at hbound
  have hlimit := ENNReal.tendsto_ofReal hbound
  rw [ENNReal.ofReal_zero] at hlimit
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlimit
    (Filter.Eventually.of_forall fun _ => zero_le)
  filter_upwards [hS.eventually_gt_atTop 0, ht.eventually_lt_const ht₀,hn.eventually_ge_atTop K,
    (tendsto_natCast_atTop_atTop : Tendsto (fun g:ℕ => (g:ℝ)) atTop atTop).eventually_ge_atTop K]
    with g hSg htG hnG hg
  have hnG' : K*(g:ℝ) ≤ n g :=
    (le_div_iff₀ (hK.trans_le hg)).mp hnG
  have hsubset :
      {X | ENNReal.ofReal (denseS P g (n g)) * η g (n g) X ≤ ENNReal.ofReal L} ⊆
      {X | η g (n g) X ≤ ENNReal.ofReal (M/denseS P g (n g))} := by
    intro X hX
    change η g (n g) X ≤ ENNReal.ofReal (M/denseS P g (n g))
    rw [ENNReal.ofReal_div_of_pos hSg]
    apply (ENNReal.le_div_iff_mul_le (Or.inl (by positivity)) (Or.inl ENNReal.ofReal_ne_top)).mpr
    rw [mul_comm]
    exact hX.trans (ENNReal.ofReal_le_ofReal (le_max_right _ _))
  refine (measure_mono hsubset).trans ((hprob g (n g) hg hnG' _ (div_pos hM hSg) htG).trans_eq ?_)
  congr 1
  simp only [div_eq_mul_inv, mul_inv_rev, mul_pow]
  ring

/-- Conditional on the sole remaining deterministic comparison, the original
cusp-zero spectral quantity diverges after multiplication by the actual S. -/
theorem actual_cusp_zero_scaled_probability_of_r2
    (RG : MulticurveRestrictionGeometry G H T) (MI : MirzakhaniIntegration G H T)
    (η : ∀ g n, G.Moduli g n (fun _ => 0) → ℝ≥0∞)
    {β c : ℝ} (hβ : 0 < β) (hc : 0 < c)
    (hR2 : ∀ g n : ℕ, 2 ≤ g → ∀ X,
      ENNReal.ofReal (c*min 1 ((markedGeodesicPenaltyInfimum T β X)^2)) ≤ η g n X)
    (n : ℕ → ℕ) (hn : DenseGrowth n) (L : ℝ) :
    Tendsto (fun g => wpProbability G g (n g)
      {X | ENNReal.ofReal (denseS P g (n g)) * η g (n g) X ≤ ENNReal.ofReal L}) atTop (𝓝 0) :=
  actual_cusp_zero_scaled_probability_from_tail η
    (actual_cusp_zero_lower_tail_of_r2 T RG MI η hβ hc hR2) n hn L

end WP.V5.DenseGeometry
