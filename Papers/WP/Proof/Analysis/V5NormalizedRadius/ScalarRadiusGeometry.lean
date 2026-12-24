import Papers.WP.Proof.Analysis.V5NormalizedRadius.VarianceRadiusScale
import Mathlib.Analysis.Calculus.MeanValue

/-! Scalar normalization of the actual saddle variance at the physical radius.
All constants precede x and h; no arbitrary upper cutoff in the cusp parameter
or new probability-model assumption is introduced. -/
noncomputable section
namespace WP.V5.Stage1.NormalizedRadius
open WP WP.Analysis Set Filter
open scoped Topology

lemma actual_mean_pos (x : ℝ) (hx : x ∈ Ioo (0:ℝ) xCritical) : 0 < Psi x := by
  have hinv := inverseY_branch x ⟨hx.1.le,hx.2⟩
  have hYpos : 0 < inverseY x := by
    by_contra he
    have hz : inverseY x=0 := le_antisymm (le_of_not_gt he) hinv.1.1
    rw [hz,XR_zero] at hinv
    linarith only [hinv.2,hx.1]
  have hp := ratioSaddle_mean_pos (inverseY x) ⟨hYpos,hinv.1.2⟩
  simpa only [hinv.2] using hp

lemma truncated_mean_upper :
    ∃ K : ℝ, 0 < K ∧ ∀ x ∈ Ioo (0:ℝ) xCritical, min 1 (Psi x) ≤ K*x := by
  let b : ℝ := xCritical/2
  have hb : 0 < b := half_pos critical_x_pos
  have hbc : b < xCritical := half_lt_self critical_x_pos
  have hdcont : ContinuousOn (deriv Psi) (Icc (0:ℝ) b) := by
    intro x hx
    exact (Psi_analyticAt_interior x ⟨hx.1,hx.2.trans_lt hbc⟩).deriv.continuousAt.continuousWithinAt
  obtain ⟨D,hD⟩ := isCompact_Icc.exists_bound_of_continuousOn hdcont
  let K : ℝ := max (max D 1) (1/b)
  have hK : 0 < K := (zero_lt_one.trans_le (le_max_right D 1)).trans_le (le_max_left _ _)
  refine ⟨K,hK,?_⟩
  intro x hx
  by_cases hxb : x ≤ b
  · have hd : ∀ t ∈ Icc (0:ℝ) b, HasDerivWithinAt Psi (deriv Psi t) (Icc (0:ℝ) b) t := by
      intro t ht
      exact (Psi_analyticAt_interior t ⟨ht.1,ht.2.trans_lt hbc⟩).differentiableAt.hasDerivAt.hasDerivWithinAt
    have he := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hD (convex_Icc (0:ℝ) b)
      (show (0:ℝ)∈Icc (0:ℝ) b from ⟨le_rfl,hb.le⟩) ⟨hx.1.le,hxb⟩
    simp only [Psi_zero_value,sub_zero,Real.norm_eq_abs,abs_of_pos hx.1] at he
    exact (min_le_right _ _).trans ((le_abs_self _).trans (he.trans
      (mul_le_mul_of_nonneg_right ((le_max_left D 1).trans (le_max_left _ _)) hx.1.le)))
  · have he : (1:ℝ) ≤ (1/b)*x := by
      have hbx : b ≤ x := le_of_not_ge hxb
      have hm := mul_le_mul_of_nonneg_left hbx (one_div_pos.mpr hb).le
      simpa only [one_div_mul_cancel hb.ne'] using hm
    exact (min_le_left _ _).trans (he.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hx.1.le))

lemma scalar_radius_geometry (c₀ : ℝ) (hc₀ : 0 < c₀) :
    ∃ c D Q : ℝ, 0 < c ∧ 0 < D ∧ 0 < Q ∧
      ∀ x ∈ Ioo (0:ℝ) xCritical, ∀ h : ℝ, 1 ≤ h →
        let ρ := c₀*min 1 (1-x/xCritical)
        let M := min h (h*Psi x)
        let σ := Real.sqrt (h*euler Psi x)
        0 < ρ ∧ 0 < M ∧ 0 < σ ∧
        c*Real.sqrt M ≤ σ*ρ ∧
        c*σ^2 ≤ h*x/ρ^2 ∧ h*x/ρ^2 ≤ D*σ^2 ∧
        h*x/(σ*ρ)^2 ≤ D ∧ x/(σ*ρ) ≤ Q := by
  obtain ⟨a,B,ha,hB,hbounds⟩ := varianceScale_global_bounds
  obtain ⟨K,hK,hmean⟩ := truncated_mean_upper
  let d : ℝ := c₀^2*a
  let b : ℝ := c₀^2*B
  have hd : 0 < d := by dsimp [d];positivity
  have hb : 0 < b := by dsimp [b];positivity
  let c : ℝ := min (Real.sqrt (d/K)) (1/b)
  let D : ℝ := 1/d
  let Q : ℝ := Real.sqrt (xCritical/d)
  have hc : 0 < c := lt_min (Real.sqrt_pos.mpr (div_pos hd hK)) (one_div_pos.mpr hb)
  have hD : 0 < D := one_div_pos.mpr hd
  have hQ : 0 < Q := Real.sqrt_pos.mpr (div_pos critical_x_pos hd)
  refine ⟨c,D,Q,hc,hD,hQ,?_⟩
  intro x hx h hh
  dsimp only
  let ε : ℝ := 1-x/xCritical
  let ρ : ℝ := c₀*min 1 ε
  let M : ℝ := min h (h*Psi x)
  let σ : ℝ := Real.sqrt (h*euler Psi x)
  have hε : 0 < ε := critical_gap_pos x hx.2
  have hε1 : ε ≤ 1 := by dsimp [ε];have he := div_nonneg hx.1.le critical_x_pos.le;linarith
  have hρeq : ρ=c₀*ε := by dsimp [ρ];rw [min_eq_right hε1]
  have hρ : 0 < ρ := by rw [hρeq];positivity
  have hhpos : 0 < h := by linarith only [hh]
  have hM : 0 < M := lt_min hhpos (mul_pos hhpos (actual_mean_pos x hx))
  have hv : 0 < euler Psi x := mul_pos hx.1 (Psi_deriv_pos_interior x ⟨hx.1.le,hx.2⟩)
  have hσ : 0 < σ := Real.sqrt_pos.mpr (mul_pos hhpos hv)
  have hσsq : σ^2=h*euler Psi x := Real.sq_sqrt (mul_pos hhpos hv).le
  have hscale : (σ*ρ)^2=c₀^2*(h*x)*varianceScale x := by
    rw [mul_pow,hσsq,hρeq,mul_pow]
    dsimp only [varianceScale,euler,ε]
    ring
  have hlo : d*(h*x) ≤ (σ*ρ)^2 := by
    rw [hscale]
    have he := mul_le_mul_of_nonneg_left (hbounds x hx).1 (mul_nonneg (sq_nonneg c₀) (mul_nonneg hhpos.le hx.1.le))
    convert! he using 1
    dsimp only [d]
    ring
  have hup : (σ*ρ)^2 ≤ b*(h*x) := by
    rw [hscale]
    have he := mul_le_mul_of_nonneg_left (hbounds x hx).2 (mul_nonneg (sq_nonneg c₀) (mul_nonneg hhpos.le hx.1.le))
    convert! he using 1
    dsimp only [b]
    ring
  have hMK : M ≤ K*(h*x) := by
    have he := mul_le_mul_of_nonneg_left (hmean x hx) hhpos.le
    have hmeq : M=h*min 1 (Psi x) := by dsimp [M];rw [mul_min_of_nonneg _ _ hhpos.le];simp only [mul_one]
    rw [hmeq]
    nlinarith only [he]
  have hcsq : c^2 ≤ d/K := by
    have he : c ≤ Real.sqrt (d/K) := min_le_left _ _
    have hesq := (sq_le_sq₀ hc.le (Real.sqrt_nonneg _)).mpr he
    rwa [Real.sq_sqrt (div_pos hd hK).le] at hesq
  have hclower : c*Real.sqrt M ≤ σ*ρ := by
    have he := mul_le_mul_of_nonneg_right hcsq hM.le
    have hmk : (d/K)*M ≤ d*(h*x) := by
      have he' := mul_le_mul_of_nonneg_left hMK (div_pos hd hK).le
      convert! he' using 1
      field_simp
    have hs : (c*Real.sqrt M)^2 ≤ (σ*ρ)^2 := by
      rw [mul_pow,Real.sq_sqrt hM.le]
      exact he.trans (hmk.trans hlo)
    exact (sq_le_sq₀ (mul_pos hc (Real.sqrt_pos.mpr hM)).le (mul_pos hσ hρ).le).mp hs
  have hcb : c*b ≤ 1 := (le_div_iff₀ hb).mp (min_le_right _ _)
  have hlower : c*σ^2 ≤ h*x/ρ^2 := by
    apply (le_div_iff₀ (sq_pos_of_pos hρ)).mpr
    have he := mul_le_mul_of_nonneg_left hup hc.le
    have he' := mul_le_mul_of_nonneg_right hcb (mul_pos hhpos hx.1).le
    nlinarith only [he,he']
  have hupper : h*x/ρ^2 ≤ D*σ^2 := by
    apply (div_le_iff₀ (sq_pos_of_pos hρ)).mpr
    have he := mul_le_mul_of_nonneg_left hlo hD.le
    dsimp only [D] at he
    rw [←mul_assoc,one_div_mul_cancel hd.ne'] at he
    nlinarith only [he]
  have hratio : h*x/(σ*ρ)^2 ≤ D := by
    apply (div_le_iff₀ (sq_pos_of_pos (mul_pos hσ hρ))).mpr
    have he := mul_le_mul_of_nonneg_left hlo hD.le
    dsimp only [D] at he
    rwa [←mul_assoc,one_div_mul_cancel hd.ne',one_mul] at he
  have hxratio : x/(σ*ρ) ≤ Q := by
    have hxlo : d*x ≤ (σ*ρ)^2 := by
      have he := mul_le_mul_of_nonneg_left hh (mul_pos hd hx.1).le
      nlinarith only [he,hlo]
    have hs : x^2 ≤ Q^2*(σ*ρ)^2 := by
      have he := mul_le_mul_of_nonneg_left hxlo (div_pos critical_x_pos hd).le
      have hxx := mul_le_mul_of_nonneg_right hx.2.le hx.1.le
      have hQsq : Q^2=xCritical/d := Real.sq_sqrt (div_pos critical_x_pos hd).le
      rw [hQsq]
      have he' : (xCritical/d)*(d*x)=xCritical*x := by field_simp
      rw [he'] at he
      nlinarith only [hxx,he]
    apply (div_le_iff₀ (mul_pos hσ hρ)).mpr
    exact (sq_le_sq₀ hx.1.le (mul_pos hQ (mul_pos hσ hρ)).le).mp (by nlinarith only [hs])
  exact ⟨hρ,hM,hσ,hclower,hlower,hupper,hratio,hxratio⟩

end WP.V5.Stage1.NormalizedRadius
