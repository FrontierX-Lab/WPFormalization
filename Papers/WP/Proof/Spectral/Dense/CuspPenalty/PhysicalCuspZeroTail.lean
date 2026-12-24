import Papers.WP.Proof.Spectral.Dense.CuspPenalty.PhysicalPenaltyInfimum

/-! The remaining implication in (R.1) from its exact deterministic
comparison (R.2) on the same original surface. -/
noncomputable section
set_option autoImplicit false
open Set MeasureTheory
open scoped Classical ENNReal

namespace WP.V5.DenseGeometry
open WP WP.External
universe u v w z
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (T : MulticurveTopology.{u,v,w,z} G H)

/-- Carry a proved penalized-geodesic WP bound through the deterministic
spectral comparison, using the exact square-root energy rescaling. -/
theorem actual_cusp_zero_lower_tail_from_penalty
    (η : ∀ g n, G.Moduli g n (fun _ => 0) → ℝ≥0∞)
    (penalty : ∀ g n, G.Moduli g n (fun _ => 0) → ℝ)
    {β c : ℝ} (hβ : 0 < β) (hc : 0 < c)
    (hNonneg : ∀ g n : ℕ, 2 ≤ g → ∀ X, 0 ≤ penalty g n X)
    (hR2 : ∀ g n : ℕ, 2 ≤ g → ∀ X,
      ENNReal.ofReal (c*min 1 ((penalty g n X)^2)) ≤ η g n X)
    (hProbability : ∃ C K u₀ : ℝ, 0 < C ∧ 1 ≤ K ∧ 0 < u₀ ∧ ∃ g₀ : ℕ,
      ∀ g n : ℕ, g₀ ≤ g → K*(g:ℝ) ≤ n →
        ∀ u : ℝ, 0 < u → u ≤ u₀ → 12*Real.pi*u ≤ β →
          wpProbability G g n {X | penalty g n X ≤ u} ≤
            ENNReal.ofReal (C*((n:ℝ)^2/Real.sqrt (g:ℝ)*u^6+u^2/Real.sqrt (n:ℝ)))) :
    ∃ C t₀ K : ℝ, 0 < C ∧ 0 < t₀ ∧ 0 < K ∧
      ∀ g n : ℕ, K ≤ (g:ℝ) → K*(g:ℝ) ≤ n → ∀ t : ℝ, 0 < t → t < t₀ →
        wpProbability G g n {X | η g n X ≤ ENNReal.ofReal t} ≤
          ENNReal.ofReal (C*((n:ℝ)^2/Real.sqrt (g:ℝ)*t^3+t/Real.sqrt (n:ℝ))) := by
  obtain ⟨C,K₀,u₀,hC,hK₀,hu₀,g₀,hprob⟩ := hProbability
  let K := max K₀ (max 2 (g₀:ℝ))
  let d := min 1 (min u₀ (β/(12*Real.pi)))
  let C₁ := C*(c⁻¹^3+c⁻¹)
  have hd : 0 < d := lt_min zero_lt_one (lt_min hu₀ (div_pos hβ (by positivity)))
  have hd₁ : d ≤ 1 := min_le_left _ _
  have hK : 0 < K := (zero_lt_one.trans_le hK₀).trans_le (le_max_left _ _)
  refine ⟨C₁,c*d^2/2,K,by dsimp only [C₁]; positivity,by positivity,hK,?_⟩
  intro g n hg hn t ht ht₀
  have hg₀ : g₀ ≤ g := by
    exact_mod_cast (((le_max_right _ _).trans (le_max_right _ _)).trans hg : (g₀:ℝ) ≤ g)
  have hg₂ : 2 ≤ g := by
    exact_mod_cast (((le_max_left _ _).trans (le_max_right _ _)).trans hg : (2:ℝ) ≤ g)
  have hn₀ : K₀*(g:ℝ) ≤ n :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _)).trans hn
  have htc : t<c := by
    have hD := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd.le hd₁ 2) hc.le
    simp only [one_pow,mul_one] at hD
    linarith only [hD,ht₀,hc]
  let u := Real.sqrt (t/c)
  have hu : 0 < u := Real.sqrt_pos.mpr (div_pos ht hc)
  have hu₂ : u^2=t/c := Real.sq_sqrt (div_nonneg ht.le hc.le)
  have huD : u ≤ d := by
    apply (sq_le_sq₀ hu.le hd.le).mp
    rw [hu₂]
    apply (div_le_iff₀ hc).mpr
    linarith only [ht₀,mul_nonneg hc.le (sq_nonneg d)]
  have huU : u ≤ u₀ := huD.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hβU : 12*Real.pi*u ≤ β := by
    have h := (le_div_iff₀ (by positivity : 0 < 12*Real.pi)).mp
      (huD.trans ((min_le_right _ _).trans (min_le_right _ _)))
    linarith only [h]
  have hInc : {X | η g n X ≤ ENNReal.ofReal t} ⊆
      {X | penalty g n X ≤ u} := by
    intro X hX
    let h := penalty g n X
    have hH : 0 ≤ h := hNonneg g n hg₂ X
    have hm : c*min 1 (h^2) ≤ t := (ENNReal.ofReal_le_ofReal_iff ht.le).mp
      ((hR2 g n hg₂ X).trans hX)
    have hH₂ : h^2 ≤ 1 := by
      by_contra! hlt
      rw [min_eq_left hlt.le,mul_one] at hm
      exact htc.not_ge hm
    rw [min_eq_right hH₂] at hm
    change h ≤ u
    apply (sq_le_sq₀ hH hu.le).mp
    rw [hu₂]
    exact (le_div_iff₀ hc).mpr (by linarith only [hm])
  apply (measure_mono hInc).trans
  apply (hprob g n hg₀ hn₀ u hu huU hβU).trans
  apply ENNReal.ofReal_le_ofReal
  have hu₆ : u^6 = (t/c)^3 := by rw [show u^6=(u^2)^3 by ring,hu₂]
  rw [hu₆,hu₂]
  let A := (n:ℝ)^2/Real.sqrt (g:ℝ)*t^3
  let B := t/Real.sqrt (n:ℝ)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hRe : 0 ≤ c⁻¹ := inv_nonneg.mpr hc.le
  have hRe₃ : 0 ≤ c⁻¹^3 := pow_nonneg hRe _
  calc
    _ = C*(c⁻¹^3*A+c⁻¹*B) := by
      dsimp only [A,B]
      simp only [div_eq_mul_inv,mul_pow]
      ring
    _ ≤ _ := by
      change _ ≤ C₁*(A+B)
      dsimp only [C₁]
      nlinarith only [mul_nonneg hC.le (mul_nonneg hRe hA),mul_nonneg hC.le (mul_nonneg hRe₃ hB)]

/-- The actual WP lower-tail estimate of (R.1), conditional on the same
surface's deterministic comparison (R.2). Its conclusion is uniform in
both integer parameters in the original dense range. -/
theorem actual_cusp_zero_lower_tail_of_r2
    (RG : MulticurveRestrictionGeometry G H T) (MI : MirzakhaniIntegration G H T)
    (η : ∀ g n, G.Moduli g n (fun _ => 0) → ℝ≥0∞)
    {β c : ℝ} (hβ : 0 < β) (hc : 0 < c)
    (hR2 : ∀ g n : ℕ, 2 ≤ g → ∀ X,
      ENNReal.ofReal (c*min 1 ((markedGeodesicPenaltyInfimum T β X)^2)) ≤ η g n X) :
    ∃ C t₀ K : ℝ, 0 < C ∧ 0 < t₀ ∧ 0 < K ∧
      ∀ g n : ℕ, K ≤ (g:ℝ) → K*(g:ℝ) ≤ n → ∀ t : ℝ, 0 < t → t < t₀ →
        wpProbability G g n {X | η g n X ≤ ENNReal.ofReal t} ≤
          ENNReal.ofReal (C*((n:ℝ)^2/Real.sqrt (g:ℝ)*t^3+t/Real.sqrt (n:ℝ))) := by
  obtain ⟨C,K,u₀,hC,hK,hu₀,g₀,hprob⟩ := actual_marked_geodesic_penalty_probability T RG MI
  exact actual_cusp_zero_lower_tail_from_penalty η
    (fun g n X => markedGeodesicPenaltyInfimum T β X) hβ hc
    (fun g n hg X => marked_geodesic_penalty_infimum_nonneg T hg β hβ.le X) hR2
    ⟨C,K,u₀,hC,hK,hu₀,g₀,fun g n hg hn u hu hU hβU => hprob g n hg hn β u hu hU hβU⟩

end WP.V5.DenseGeometry
