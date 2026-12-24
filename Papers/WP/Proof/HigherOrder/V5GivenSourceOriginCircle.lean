import Papers.WP.Proof.HigherOrder.V5GivenSourceOriginDiskComparison
import Papers.WP.Proof.Analysis.CircleCoefficientLocalization

set_option maxHeartbeats 2000000
noncomputable section
namespace WP.HigherOrder.V5
open Set MeasureTheory WP.Analysis WP.V5.Task2.HigherOrder.Remaining2
open scoped Topology

lemma source_centered_norm_circlePGF (F : ℂ → ℂ) (x σ t : ℝ) (k : ℕ) :
    ‖sourceCentered F x σ k ((t:ℂ)*Complex.I)‖ =
      ‖sourceCirclePGF F x (Complex.exp ((t/σ:ℝ)*Complex.I))‖ := by
  have he : ‖Complex.exp (-(k:ℂ)*((t:ℂ)*Complex.I)/(σ:ℂ))‖=1 := by
    rw [Complex.norm_exp]
    simp only [Complex.div_ofReal_re,Complex.mul_re,Complex.mul_im,Complex.neg_re,
      Complex.neg_im,Complex.natCast_re,Complex.natCast_im,Complex.ofReal_re,
      Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,mul_one,zero_mul,
      sub_zero,neg_zero,zero_div,Real.exp_zero]
  have ht : ((t:ℂ)*Complex.I)/(σ:ℂ)=((t/σ:ℝ):ℂ)*Complex.I := by push_cast;ring
  unfold sourceCentered sourceCirclePGF
  rw [norm_div,norm_mul,he,one_mul,ht,norm_div]

lemma source_model_ratio_formula (g p : ℕ) (L : ℕ → ℂ → ℂ) (S Bc Yc : ℂ → ℂ)
    (κ : ℝ) (x z : ℂ) (hbase : (markedModel g p 0/Real.pi:ℂ) ≠ 0)
    (hB : Bc x ≠ 0)
    (hP : finiteMarkedFactor L (complexity g p:ℝ) ⌊κ*(complexity g p:ℝ)⌋₊ (Yc x) ≠ 0) :
    sourceFiniteModel g p L S Bc Yc κ z/sourceFiniteModel g p L S Bc Yc κ x =
      Complex.exp ((complexity g p:ℂ)*(S z-S x))*(Bc z/Bc x)*
        (finiteMarkedFactor L (complexity g p:ℝ) ⌊κ*(complexity g p:ℝ)⌋₊ (Yc z)/
          finiteMarkedFactor L (complexity g p:ℝ) ⌊κ*(complexity g p:ℝ)⌋₊ (Yc x)) := by
  have he : Complex.exp ((complexity g p:ℂ)*(S z-S x)) =
      Complex.exp ((complexity g p:ℂ)*S z)/Complex.exp ((complexity g p:ℂ)*S x) := by
    rw [←Complex.exp_sub]
    congr 1
    ring
  rw [he]
  unfold sourceFiniteModel
  dsimp only
  field_simp [(div_ne_zero_iff.mp hbase).1,hB,hP]
  simp only [Complex.ofReal_natCast,mul_comm]
  ring

lemma given_source_origin_circle_gaussian (_P : PsiTheory) (g p k : ℕ) (hs : Stable g p)
    (Ω U : Set ℂ) (L : ℕ → ℂ → ℂ) (S Bc Yc : ℂ → ℂ) (κ ρ : ℝ)
    (hsource : OrdinaryMarkedSourceGerms p Ω U S Bc Yc)
    (hUρ : Metric.closedBall (0:ℂ) ρ ⊆ U)
    (hLa : ∀ j, AnalyticOnNhd ℂ (L j) Ω)
    (hB : ∀ z : ℂ, ‖z‖ ≤ ρ → 1/2 ≤ ‖Bc z‖ ∧ ‖Bc z‖ ≤ 2)
    (hP : ∀ z ∈ Ω, 1/2 ≤ ‖finiteMarkedFactor L (complexity g p:ℝ) ⌊κ*(complexity g p:ℝ)⌋₊ z‖ ∧
      ‖finiteMarkedFactor L (complexity g p:ℝ) ⌊κ*(complexity g p:ℝ)⌋₊ z‖ ≤ 2)
    (hphase : ∀ x ∈ Ioo (0:ℝ) ρ, ∀ θ : ℝ,
      (S ((x:ℂ)*Complex.exp ((θ:ℂ)*Complex.I))-S x).re ≤ -(x/2)*(1-Real.cos θ))
    (hh : 0 < (complexity g p:ℝ)) (x : ℝ) (hx : x ∈ Ioo (0:ℝ) ρ)
    (hxc : x < xCritical) (hvx : euler Psi x ≤ 4*x) :
    let σ := Real.sqrt ((complexity g p:ℝ)*euler Psi x)
    (∀ t ∈ Icc (-(Real.pi*σ)) (Real.pi*σ),
      ‖sourceCentered (sourceFiniteModel g p L S Bc Yc κ) x σ k ((t:ℂ)*Complex.I)‖ ≤
        16*Real.exp (-t^2/(4*Real.pi^2))) ∧
    WP.coeff (sourceFiniteModel g p L S Bc Yc κ) k =
      (x:ℂ)⁻¹^k/(2*(Real.pi:ℂ))*(∫ θ : ℝ in -Real.pi..Real.pi,
        Complex.exp (-Complex.I*(k:ℂ)*(θ:ℂ))*
          sourceFiniteModel g p L S Bc Yc κ ((x:ℂ)*Complex.exp (Complex.I*(θ:ℂ)))) := by
  let M := sourceFiniteModel g p L S Bc Yc κ
  have hbase : (markedModel g p 0/Real.pi:ℂ) ≠ 0 := by
    simpa only [Complex.ofReal_div] using Complex.ofReal_ne_zero.mpr
      (div_pos (markedModel_pos_parameter g p hs 0 ⟨le_rfl,y₀_pos⟩) Real.pi_pos).ne'
  have hbranch := hsource.2.2.2.2.2.2.2.2.2.2.2.1
  have hmem (z : ℂ) (hz : ‖z‖ ≤ ρ) : z ∈ U := hUρ (by simpa only [Metric.mem_closedBall,dist_zero_right] using hz)
  have hxnorm : ‖(x:ℂ)‖ ≤ ρ := by rw [Complex.norm_of_nonneg hx.1.le];exact hx.2.le
  have hBx := hB x hxnorm
  have hPx := hP (Yc x) (hbranch _ (hmem x hxnorm)).1
  have hBpos : 0 < ‖Bc x‖ := by linarith [hBx.1]
  have hPpos : 0 < ‖finiteMarkedFactor L (complexity g p:ℝ) ⌊κ*(complexity g p:ℝ)⌋₊ (Yc x)‖ := by linarith [hPx.1]
  have hcirc (θ : ℝ) (_hθ : |θ| ≤ Real.pi) :
      ‖sourceCirclePGF M x (Complex.exp ((θ:ℂ)*Complex.I))‖ ≤
        16*Real.exp (-((complexity g p:ℝ)*x/2)*(1-Real.cos θ)) := by
    let z : ℂ := (x:ℂ)*Complex.exp ((θ:ℂ)*Complex.I)
    have hz : ‖z‖ ≤ ρ := by dsimp only [z];rw [norm_mul,Complex.norm_of_nonneg hx.1.le,Complex.norm_exp_ofReal_mul_I,mul_one];exact hx.2.le
    have hBz := hB z hz
    have hPz := hP (Yc z) (hbranch _ (hmem z hz)).1
    have hBratio : ‖Bc z/Bc x‖ ≤ 4 := by rw [norm_div];apply (div_le_iff₀ hBpos).mpr;linarith [hBz.2,hBx.1]
    have hPratio : ‖finiteMarkedFactor L (complexity g p:ℝ) ⌊κ*(complexity g p:ℝ)⌋₊ (Yc z)/
        finiteMarkedFactor L (complexity g p:ℝ) ⌊κ*(complexity g p:ℝ)⌋₊ (Yc x)‖ ≤ 4 := by
      rw [norm_div];apply (div_le_iff₀ hPpos).mpr;linarith [hPz.2,hPx.1]
    have he : ‖Complex.exp ((complexity g p:ℂ)*(S z-S x))‖ ≤
        Real.exp (-((complexity g p:ℝ)*x/2)*(1-Real.cos θ)) := by
      rw [Complex.norm_exp]
      apply Real.exp_le_exp.mpr
      simp only [Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero]
      convert! mul_le_mul_of_nonneg_left (hphase x hx θ) hh.le using 1;ring
    change ‖sourceFiniteModel g p L S Bc Yc κ z/sourceFiniteModel g p L S Bc Yc κ x‖ ≤ _
    rw [source_model_ratio_formula g p L S Bc Yc κ x z hbase (norm_pos_iff.mp hBpos) (norm_pos_iff.mp hPpos),norm_mul,norm_mul]
    have hb := mul_le_mul (mul_le_mul he hBratio (norm_nonneg _) (Real.exp_pos _).le) hPratio
      (norm_nonneg _) (mul_nonneg (Real.exp_pos _).le (by norm_num : (0:ℝ)≤4))
    nlinarith
  dsimp only
  constructor
  · intro t ht
    have hv := (physical_mean_variance_positive x ⟨hx.1,hxc⟩).2
    have hb := scaled_circle_gaussian_bound (sourceCirclePGF M x) 16 (complexity g p:ℝ) x (euler Psi x) k
      (by norm_num) hh hx.1 hv hvx hcirc t
    rw [scaledCenteredFourier_norm,Set.indicator_of_mem ht] at hb
    rw [source_centered_norm_circlePGF]
    exact hb
  · have hMa := source_finite_model_holomorphic g p Ω U L S Bc Yc κ hsource hLa
    have hxclosed : Metric.closedBall (0:ℂ) x ⊆ U :=
      (Metric.closedBall_subset_closedBall hx.2.le).trans hUρ
    have he := coefficient_centered_circle_identity M x 1 k hx.1 (hMa.mono hxclosed)
    simp only [one_mul,mul_one] at he
    have hxpow : (x:ℂ)^k ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hx.1.ne')
    have hi : (∫ θ : ℝ in -Real.pi..Real.pi,
        Complex.exp (-(k:ℂ)*(θ:ℂ)*Complex.I)*M ((x:ℂ)*Complex.exp ((θ:ℂ)*Complex.I))) =
        ∫ θ : ℝ in -Real.pi..Real.pi,
          Complex.exp (-Complex.I*(k:ℂ)*(θ:ℂ))*M ((x:ℂ)*Complex.exp (Complex.I*(θ:ℂ))) := by
      apply intervalIntegral.integral_congr
      intro θ _hθ
      dsimp only
      rw [show -(k:ℂ)*(θ:ℂ)*Complex.I = -Complex.I*(k:ℂ)*(θ:ℂ) by ring,mul_comm (θ:ℂ) Complex.I]
    rw [hi] at he
    apply (mul_left_cancel₀ hxpow)
    rw [he,inv_pow]
    push_cast
    field_simp
    rfl

end WP.HigherOrder.V5
