import Papers.WP.Proof.Coefficients.V5TriangularUniform.LogRemainder
import Papers.WP.Proof.Coefficients.V5TriangularUniform.ContractionDecay

set_option maxHeartbeats 4000000
noncomputable section
namespace WP.V5.CoefficientsVolume.TriangularUniform
open Set Filter MeasureTheory WP.Task2.CoefficientsWindows WP.V5.CoefficientsVolume.TriangularPMF
open scoped Topology

def fluctuationScale (p : PMF ℕ) (h : ℕ) : ℝ := Real.sqrt ((h:ℝ)*lawVariance p)

lemma fluctuationScale_pos (p : PMF ℕ) (h : ℕ) (z c C : ℝ) (hh : 1≤h) (hc : 0<c)
    (hsource : TriangularHypotheses p z c C) : 0<fluctuationScale p h := by
  have hp : 0<(h:ℝ) := by exact_mod_cast (show 0<h by omega)
  exact Real.sqrt_pos.mpr (mul_pos hp (lt_of_lt_of_le (mul_pos hc hsource.1) (source_variance_bounds p z c C hsource).1))

lemma scale_inverse_bound (p : PMF ℕ) (h : ℕ) (z c C : ℝ) (hh : 1≤h) (hc : 0<c)
    (hsource : TriangularHypotheses p z c C) :
    (h:ℝ)*z/(fluctuationScale p h)^2≤1/c := by
  have hs := fluctuationScale_pos p h z c C hh hc hsource
  have hl := mul_le_mul_of_nonneg_left (source_variance_bounds p z c C hsource).1 (Nat.cast_nonneg (α:=ℝ) h)
  have he : (fluctuationScale p h)^2=(h:ℝ)*lawVariance p := Real.sq_sqrt (Real.sqrt_pos.mp hs).le
  apply (div_le_div_iff₀ (sq_pos_of_pos hs) hc).mpr
  rw [he]
  nlinarith only [hl]

lemma scaled_logarithmic_error (p : PMF ℕ) (h m : ℕ) (z c C : ℝ)
    (hh : 1≤h) (hc : 0<c) (hC : 0<C) (hsource : TriangularHypotheses p z c C)
    (hcenter : |(m:ℝ)-(h:ℝ)*lawMean p|≤1) (ℓ : ℝ→ℂ)
    (hR : ∀ θ∈Icc (-Real.pi) Real.pi,
      ‖ℓ θ-Complex.I*(lawMean p:ℂ)*θ+(lawVariance p:ℂ)*(θ:ℂ)^2/2‖≤C*z*|θ|^3)
    (t : ℝ) (ht : |t/fluctuationScale p h|≤Real.pi) :
    ‖(h:ℂ)*ℓ (t/fluctuationScale p h)-Complex.I*(m:ℂ)*(t/fluctuationScale p h)+(t:ℂ)^2/2‖≤
      ((C/c)*|t|^3+|t|)/fluctuationScale p h := by
  let σ : ℝ := fluctuationScale p h
  let θ : ℝ := t/σ
  rw [←Complex.ofReal_div]
  have hs : 0<σ := fluctuationScale_pos p h z c C hh hc hsource
  have hp : 0<(h:ℝ) := by exact_mod_cast (show 0<h by omega)
  have he : σ^2=(h:ℝ)*lawVariance p := Real.sq_sqrt (Real.sqrt_pos.mp hs).le
  have hθ : θ∈Icc (-Real.pi) Real.pi := abs_le.mp ht
  have halg : (h:ℂ)*ℓ θ-Complex.I*(m:ℂ)*θ+(t:ℂ)^2/2=
      (h:ℂ)*(ℓ θ-Complex.I*(lawMean p:ℂ)*θ+(lawVariance p:ℂ)*(θ:ℂ)^2/2)+
        Complex.I*(((h:ℝ)*lawMean p-(m:ℝ):ℝ):ℂ)*θ := by
    have heC : (σ:ℂ)^2=(h:ℂ)*(lawVariance p:ℂ) := by exact_mod_cast he
    have hσc : (σ:ℂ)≠0 := by exact_mod_cast hs.ne'
    have hvarθ : (h:ℂ)*(lawVariance p:ℂ)*(θ:ℂ)^2=(t:ℂ)^2 := by
      dsimp only [θ]
      push_cast
      rw [div_pow,←heC]
      field_simp
    push_cast
    linear_combination -(1/2:ℂ)*hvarθ

  have hphase : ‖Complex.I*(((h:ℝ)*lawMean p-(m:ℝ):ℝ):ℂ)*(θ:ℂ)‖≤|θ| := by
    rw [norm_mul,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
    have hm : |(h:ℝ)*lawMean p-(m:ℝ)|≤1 := by simpa only [abs_sub_comm] using hcenter
    exact mul_le_of_le_one_left (abs_nonneg θ) hm
  have hnorm : ‖(h:ℂ)*ℓ θ-Complex.I*(m:ℂ)*θ+(t:ℂ)^2/2‖≤(h:ℝ)*(C*z*|θ|^3)+|θ| := by
    rw [halg]
    apply (norm_add_le _ _).trans
    rw [norm_mul,Complex.norm_natCast]
    exact add_le_add (mul_le_mul_of_nonneg_left (hR θ hθ) hp.le) hphase
  have hi := scale_inverse_bound p h z c C hh hc hsource
  have hcoef : (h:ℝ)*(C*z*|θ|^3)=(C*((h:ℝ)*z/σ^2)*|t|^3)/σ := by
    dsimp only [θ]
    rw [abs_div,abs_of_pos hs,div_pow]
    field_simp
  have htail : |θ|=|t|/σ := by dsimp only [θ];rw [abs_div,abs_of_pos hs]
  have hm := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hi hC.le) (pow_nonneg (abs_nonneg t) 3)
  calc
    _≤(h:ℝ)*(C*z*|θ|^3)+|θ| := hnorm
    _=(C*((h:ℝ)*z/σ^2)*|t|^3)/σ+|t|/σ := by rw [hcoef,htail]
    _≤(C*(1/c)*|t|^3)/σ+|t|/σ := add_le_add (div_le_div_of_nonneg_right hm hs.le) le_rfl
    _=((C/c)*|t|^3+|t|)/σ := by ring

end WP.V5.CoefficientsVolume.TriangularUniform
