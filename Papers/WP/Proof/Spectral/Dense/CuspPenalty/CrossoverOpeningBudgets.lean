import Papers.WP.Proof.Spectral.Dense.CuspPenalty.CrossoverTrialScales
import Papers.WP.Proof.Geometry.ActualCuspCutoff.BadCuspMean

/-! Compare the literal N.1 input u = sqrt(k+1) to the same moving
band endpoints used by the P.4 probability and P.2 spectral budgets. -/

noncomputable section
set_option autoImplicit false
open WP.V5.Spectral.PlanarCutoffs

namespace WP.V5.DenseGeometry

/-- The uniform N.1 resistance budgets allow a real central scale and
an integer cap size. The upper band admits the literal shifted mark
`ϵ * (k - 1)` used in the subcubic window. -/
theorem resistance_budgets_on_real_band (K : ℝ) (k : ℕ) (hK : 3 ≤ K)
    (hk₀ : K ≤ (k : ℝ) + 1) (hk₁ : (k : ℝ) + 1 ≤ 2*K + 2) :
    let u := Real.sqrt ((k:ℝ)+1)
    1≤u ∧ u≤2*Real.sqrt K ∧
      resistanceFailureRate u ≤ K^(-1/6:ℝ)*Real.log K ∧
      (Real.log u)⁻¹ ≤ 2*(Real.log K)⁻¹ := by
  intro u
  have hK₀ : 0 ≤ K := by linarith
  have hu₀ : Real.sqrt K ≤ u := Real.sqrt_le_sqrt hk₀
  have hS₁ : 1 ≤ Real.sqrt K := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (show (1:ℝ) ≤ K by linarith)
  have hu₁ : 1 ≤ u := hS₁.trans hu₀
  have huUpper : u ≤ 2*Real.sqrt K := by
    calc
      _ ≤ Real.sqrt (4*K) := Real.sqrt_le_sqrt (by linarith)
      _ = _ := by rw [Real.sqrt_mul (by norm_num : (0:ℝ)≤4)]; norm_num
  have hProd : 0 ≤ (K-3)*K := mul_nonneg (by linarith) hK₀
  have huK : u ≤ K := by
    calc
      _ ≤ Real.sqrt (K^2) := Real.sqrt_le_sqrt (by nlinarith only [hk₁,hK,hProd])
      _ = _ := Real.sqrt_sq hK₀
  have huP : 0 < u := zero_lt_one.trans_le hu₁
  have hLogU := Real.log_le_log huP huK
  have hFactor : u^(-1/3:ℝ) ≤ K^(-1/6:ℝ) := by
    calc
      _ ≤ (Real.sqrt K)^(-1/3:ℝ) :=
        Real.rpow_le_rpow_of_nonpos (Real.sqrt_pos.mpr (by linarith)) hu₀ (by norm_num)
      _ = _ := by rw [Real.sqrt_eq_rpow,← Real.rpow_mul hK₀]; norm_num
  have hLogK : 0 < Real.log K := Real.log_pos (by linarith)
  have hLogL := Real.log_le_log (Real.sqrt_pos.mpr (by linarith : (0:ℝ)<K)) hu₀
  rw [Real.log_sqrt (by linarith : 0 < K).le] at hLogL
  have hLogHalf : Real.log K/2 ≤ Real.log u := by linarith
  refine ⟨hu₁,huUpper,?_,?_⟩
  · unfold resistanceFailureRate
    exact mul_le_mul hFactor hLogU (Real.log_nonneg hu₁) (Real.rpow_nonneg hK₀ _)
  · calc
      _ ≤ (Real.log K/2)⁻¹ :=
        inv_anti₀ (by positivity) hLogHalf
      _ = _ := by rw [inv_div,div_eq_mul_inv]

/-- The N.1 resistance budgets in the exact finite-cubic integer band. -/
theorem crossover_resistance_budgets_on_band (K k : ℕ) (hK : 3≤K)
    (hk₀ : K≤k) (hk₁ : k≤2*K) :
    let u := Real.sqrt ((k:ℝ)+1)
    1≤u ∧ u≤2*Real.sqrt (K:ℝ) ∧
      resistanceFailureRate u ≤ (K:ℝ)^(-1/6:ℝ)*Real.log (K:ℝ) ∧
      (Real.log u)⁻¹ ≤ 2*(Real.log (K:ℝ))⁻¹ := by
  have hKR : (3:ℝ) ≤ K := by exact_mod_cast hK
  have hl : (K:ℝ) ≤ k := by exact_mod_cast hk₀
  have hu : (k:ℝ) ≤ 2*(K:ℝ) := by exact_mod_cast hk₁
  exact resistance_budgets_on_real_band K k hKR (by linarith) (by linarith)

/-- The N.1 original area and reciprocal log costs plus the O.2 opening
costs fit the exact budgets consumed by the true cubic P.2 min--max. -/
theorem crossover_opened_cutoff_budgets_on_band (K k : ℕ) (hK : 3≤K)
    (hk₀ : K≤k) (hk₁ : k≤2*K) (a b e f L Y : ℝ)
    (ha : 0≤a) (hb : 0≤b) (he : 0≤e) (hf : 0≤f) (hL : 0≤L) (hY : 0≤Y) :
    let u := Real.sqrt ((k:ℝ)+1)
    a*u+b*L ≤ (2*a+b)*(Real.sqrt (K:ℝ)+L) ∧
      e*(Real.log u)⁻¹+f*L^2*Y ≤ (2*e+f)*((Real.log (K:ℝ))⁻¹+L^2*Y) := by
  intro u
  obtain ⟨_,hS,_,hE⟩ := crossover_resistance_budgets_on_band K k hK hk₀ hk₁
  have hKR : (3:ℝ) ≤ K := by exact_mod_cast hK
  have hLog : 0 ≤ (Real.log (K:ℝ))⁻¹ := inv_nonneg.mpr (Real.log_nonneg (by linarith))
  have hArea := mul_le_mul_of_nonneg_left hS ha
  have hEnergy := mul_le_mul_of_nonneg_left hE he
  have hA₁ := mul_nonneg hb (Real.sqrt_nonneg (K:ℝ))
  have hA₂ := mul_nonneg ha hL
  have hE₁ := mul_nonneg hf hLog
  have hE₂ := mul_nonneg he (mul_nonneg (sq_nonneg L) hY)
  exact ⟨by nlinarith only [hArea,hA₁,hA₂],by nlinarith only [hEnergy,hE₁,hE₂]⟩

end WP.V5.DenseGeometry
