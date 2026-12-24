import Papers.WP.Proof.HigherOrder.V5GlobalNormalizerDomain

set_option maxHeartbeats 1800000
noncomputable section
namespace WP.HigherOrder.V5
open Set Filter WP.Analysis
open scoped Topology

/-- The standardization is the actual principal square root of the actual
variance unit. Its full physical trace is derived on the common domain. -/
lemma global_variance_normalizer (k : CriticalKernelUnits)
    (V : Set ℂ) (_h0V : (0:ℂ) ∈ V)
    (hv : AnalyticOnNhd ℂ k.varianceUnit V)
    (hvpos : ∀ z ∈ V, 0 < (k.varianceUnit z).re)
    (hphys : ∀ δ ∈ Ioo (0:ℝ) y₀,
      k.A (δ:ℂ)=(WP.A (y₀-δ):ℂ) ∧
      (WP.a (y₀-δ):ℂ)=(δ:ℂ)*k.a₁ (δ:ℂ) ∧
      (WP.r (y₀-δ):ℂ)=(δ:ℂ)*k.r₁ (δ:ℂ))
    (hp : AnalyticOnNhd ℂ k.psiUnit V) :
    ∃ L : ℂ → ℂ, AnalyticOnNhd ℂ L V ∧
      L 0=(((Real.sqrt (5*y₀^2))⁻¹:ℝ):ℂ) ∧
      (∀ z ∈ V, L z ≠ 0) ∧
      ∀ δ ∈ Ioo (0:ℝ) y₀, (δ:ℂ) ∈ V →
        (δ:ℂ)^2*L (δ:ℂ)=((Real.sqrt (euler Psi (XR (y₀-δ))))⁻¹:ℝ) ∧
        k.psiUnit (δ:ℂ)*L (δ:ℂ)=
          ((Psi (XR (y₀-δ))/Real.sqrt (euler Psi (XR (y₀-δ))):ℝ):ℂ) := by
  let L : ℂ → ℂ := fun δ => (Complex.sqrt (k.varianceUnit δ))⁻¹
  have hs (z : ℂ) (hz : z ∈ V) : AnalyticAt ℂ (fun δ => Complex.sqrt (k.varianceUnit δ)) z :=
    (complex_sqrt_analyticAt (Or.inl (hvpos z hz))).comp (hv z hz)
  have hsn (z : ℂ) (hz : z ∈ V) : Complex.sqrt (k.varianceUnit z) ≠ 0 := by
    intro he
    have hv0 : k.varianceUnit z=0 := by
      have heq : Complex.sqrt (k.varianceUnit z)^2=k.varianceUnit z :=
        Complex.cpow_nat_inv_pow _ (by norm_num : (2:ℕ) ≠ 0)
      rw [he,zero_pow (by norm_num)] at heq
      exact heq.symm
    have hpos := hvpos z hz
    rw [hv0,Complex.zero_re] at hpos
    exact lt_irrefl _ hpos
  have hv0 : 0 < 5*y₀^2 := mul_pos (by norm_num) (sq_pos_of_pos y₀_pos)
  have hsc : Complex.sqrt (k.varianceUnit 0)=((Real.sqrt (5*y₀^2):ℝ):ℂ) := by
    rw [k.varianceUnit_zero]
    exact Complex.sqrt_of_nonneg (by exact_mod_cast hv0.le)
  refine ⟨L,(fun z hz => (hs z hz).inv (hsn z hz)),?_,?_,?_⟩
  · dsimp only [L]
    rw [hsc,Complex.ofReal_inv]
  · intro z hz
    exact inv_ne_zero (hsn z hz)
  · intro δ hδ hδV
    have hY : y₀-δ ∈ Ioo (0:ℝ) y₀ := ⟨sub_pos.mpr hδ.2,sub_lt_self _ hδ.1⟩
    have hvp := ratioSaddle_variance_pos (y₀-δ) hY
    have hvar := critical_units_full_variance_physical k hphys δ hδ (hp _ hδV)
    have hpsi := critical_units_full_psi_physical k hphys δ hδ
    have hsq : Complex.sqrt (k.varianceUnit (δ:ℂ))=
        ((Real.sqrt (euler Psi (XR (y₀-δ)))*δ^2:ℝ):ℂ) := by
      rw [hvar]
      rw [Complex.sqrt_of_nonneg (by exact_mod_cast (mul_nonneg hvp.le (pow_nonneg hδ.1.le 4)))]
      simp only [Complex.ofReal_re]
      congr 1
      rw [Real.sqrt_mul hvp.le,show δ^4=(δ^2)^2 by ring,Real.sqrt_sq (sq_nonneg δ)]
    have hdn : (δ:ℂ) ≠ 0 := by exact_mod_cast hδ.1.ne'
    have hvn : ((Real.sqrt (euler Psi (XR (y₀-δ)))):ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr hvp).ne'
    constructor
    · dsimp only [L]
      rw [hsq]
      push_cast
      field_simp
    · rw [hpsi]
      dsimp only [L]
      rw [hsq]
      push_cast
      field_simp

end WP.HigherOrder.V5
