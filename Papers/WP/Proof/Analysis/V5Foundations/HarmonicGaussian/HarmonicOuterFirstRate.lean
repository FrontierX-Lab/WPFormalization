import Papers.WP.Proof.Analysis.HarmonicDamped
/-! First inverse-h integral budgets for the actual outer Fourier envelopes. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.FoundationsHarmonicGaussianProof
open WP.Analysis MeasureTheory Set

lemma geometric_outer_first_rate (ρ:ℝ) (hρ:0≤ρ) (hρ1:ρ<1) :
    ∃C:ℝ,0<C ∧ ∀h:ℕ,1≤h → (∫t:ℝ,geometricOuterEnvelope ρ h t)≤C/(h:ℝ) := by
  have hs : Summable (fun n:ℕ => (n:ℝ)^2*ρ^n) :=
    summable_pow_mul_geometric_of_norm_lt_one 2 (by rwa [Real.norm_eq_abs,abs_of_nonneg hρ])
  let C := 2*Real.pi*((∑'n:ℕ,(n:ℝ)^2*ρ^n)+1)
  have hS : 0≤∑'n:ℕ,(n:ℝ)^2*ρ^n := tsum_nonneg (fun n => by positivity)
  refine ⟨C,by dsimp [C];positivity,?_⟩
  intro h hh
  have hhR : (1:ℝ)≤h := by exact_mod_cast hh
  have hhp : (0:ℝ)<h := by linarith
  have hr : Real.sqrt (h:ℝ)≤h := by
    nlinarith [Real.sqrt_nonneg (h:ℝ),Real.sq_sqrt hhp.le]
  have ht := hs.le_tsum h (fun n _ => by positivity [hρ])
  rw [geometricOuterEnvelope_integral]
  apply (le_div_iff₀ hhp).mpr
  have hm := mul_le_mul_of_nonneg_right hr (show 0≤(h:ℝ)*ρ^h by positivity)
  have ht' := mul_le_mul_of_nonneg_left ht Real.pi_pos.le
  have hm2 := mul_le_mul_of_nonneg_left hm (show 0≤2*Real.pi by positivity)
  dsimp [C]
  nlinarith [Real.pi_pos]

lemma gaussian_outer_first_rate (δ γ:ℝ) (hδ:0<δ) (hγ:0<γ) (h:ℕ) (hh:1≤h) :
    (∫t:ℝ,gaussianOuterTail δ γ h t)≤
      (∫t:ℝ,|t|^2*Real.exp (-γ*t^2))/(δ^2*(h:ℝ)) := by
  have hhp : (0:ℝ)<h := by exact_mod_cast (show 0<h by omega)
  have hd : 0<δ^2*(h:ℝ) := by positivity
  have hI := (abs_pow_gaussian_integrable γ hγ 2).div_const (δ^2*(h:ℝ))
  have hpoint (t:ℝ) : gaussianOuterTail δ γ h t≤
      (|t|^2*Real.exp (-γ*t^2))/(δ^2*(h:ℝ)) := by
    unfold gaussianOuterTail
    split_ifs with ht
    · have hbase : δ^2*(h:ℝ)≤|t|^2 := by
        have hp : 0≤δ*Real.sqrt (h:ℝ) := by positivity
        have hs := pow_le_pow_left₀ hp ht.le 2
        rw [mul_pow,Real.sq_sqrt hhp.le] at hs
        exact hs
      apply (le_div_iff₀ hd).mpr
      convert mul_le_mul_of_nonneg_right hbase (Real.exp_pos (-γ*t^2)).le using 1; ring
    · positivity
  calc
    _≤∫t:ℝ,(|t|^2*Real.exp (-γ*t^2))/(δ^2*(h:ℝ)) :=
      integral_mono (gaussianOuterTail_integrable δ γ hγ h) hI hpoint
    _=_ := integral_div _ _

end WP.V5.FoundationsHarmonicGaussianProof
