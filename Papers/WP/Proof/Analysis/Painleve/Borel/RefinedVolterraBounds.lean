import Papers.WP.Proof.Analysis.Painleve.Borel.VolterraOperatorBounds
import Papers.WP.Proof.Analysis.Painleve.Borel.VolterraOperatorAlgebra

/-! Bounds using the actual product |p| |(p²-1)⁻¹|. Unlike a separate
radius bound, this constant can stay uniform along an unbounded nonreal ray. -/
noncomputable section
namespace WP.Analysis.PainleveBorel
open Set
variable {K : Set ℂ} [CompactSpace K]

lemma square_exp_bound (p : ℂ) (b : ℝ) (hb : 0<b) :
    ‖p‖^2≤(2/b^2)*Real.exp (b*‖p‖) := by
  have he := Real.pow_div_factorial_le_exp (b*‖p‖) (by positivity) 2
  norm_num [Nat.factorial, mul_pow] at he
  rw [show (2/b^2)*Real.exp (b*‖p‖)=2*Real.exp (b*‖p‖)/b^2 by ring]
  apply (le_div_iff₀ (pow_pos hb 2)).mpr
  nlinarith

lemma cubic_denominator_exp_bound (p : ℂ) (B b : ℝ) (hB : 0≤B) (hb : 0<b)
    (hprod : ‖p‖*‖(p^2-1)⁻¹‖≤B) :
    ‖(p^2-1)⁻¹‖*‖(196/1875:ℂ)*p^3‖≤
      (2*(196/1875)*B/b^2)*Real.exp (b*‖p‖) := by
  have hq : ‖(196/1875:ℂ)‖=(196/1875:ℝ) := by norm_num [norm_div]
  rw [norm_mul, hq, norm_pow]
  calc
    _ = (196/1875)*(‖p‖*‖(p^2-1)⁻¹‖)*‖p‖^2 := by ring
    _ ≤ (196/1875)*B*‖p‖^2 := by gcongr
    _ ≤ (196/1875)*B*((2/b^2)*Real.exp (b*‖p‖)) :=
      mul_le_mul_of_nonneg_left (square_exp_bound p b hb) (by positivity)
    _ = _ := by ring

lemma linear_denominator_exp_bound (hK : Convex ℝ K) (h0 : (0:ℂ)∈K)
    (B b : ℝ) (hb : 0<b) (u : C(K,ℂ)) (p : K)
    (hprod : ‖(p:ℂ)‖*‖((p:ℂ)^2-1)⁻¹‖≤B) :
    ‖((p:ℂ)^2-1)⁻¹‖*‖(p:ℂ)^2*continuousLinearPrimitive hK h0 (exponentialLift b u) p‖≤
      (B/b)*‖u‖*Real.exp (b*‖(p:ℂ)‖) := by
  calc
    _ ≤ ‖((p:ℂ)^2-1)⁻¹‖*((‖(p:ℂ)‖/b)*‖u‖*Real.exp (b*‖(p:ℂ)‖)) :=
      mul_le_mul_of_nonneg_left (continuousLinearPrimitive_exp_bound hK h0 b hb u p) (norm_nonneg _)
    _ = ((‖(p:ℂ)‖*‖((p:ℂ)^2-1)⁻¹‖)/b)*‖u‖*Real.exp (b*‖(p:ℂ)‖) := by ring
    _ ≤ _ := by gcongr

lemma convolution_denominator_exp_bound (hK : Convex ℝ K) (h0 : (0:ℂ)∈K)
    (B b : ℝ) (u v : C(K,ℂ)) (p : K)
    (hprod : ‖(p:ℂ)‖*‖((p:ℂ)^2-1)⁻¹‖≤B) :
    ‖((p:ℂ)^2-1)⁻¹‖*‖(p:ℂ)*continuousConvolution hK h0 (exponentialLift b u) (exponentialLift b v) p‖≤
      B*(‖u‖*‖v‖*Real.exp (b*‖(p:ℂ)‖)) := by
  calc
    _ ≤ ‖((p:ℂ)^2-1)⁻¹‖*(‖(p:ℂ)‖*(‖u‖*‖v‖*Real.exp (b*‖(p:ℂ)‖))) :=
      mul_le_mul_of_nonneg_left (continuousConvolution_exp_bound hK h0 b u v p) (norm_nonneg _)
    _ = (‖(p:ℂ)‖*‖((p:ℂ)^2-1)⁻¹‖)*(‖u‖*‖v‖*Real.exp (b*‖(p:ℂ)‖)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hprod (by positivity)

lemma weightedVolterraOperator_refined_norm_le (hK : Convex ℝ K) (h0 : (0:ℂ)∈K)
    (hden : ∀ p : K, (p:ℂ)^2-1≠0) (B b : ℝ) (hB : 0≤B) (hb : 0<b)
    (hBb : ∀ p : K, ‖(p:ℂ)‖*‖((p:ℂ)^2-1)⁻¹‖≤B) (u : C(K,ℂ)) :
    ‖weightedVolterraOperator hK h0 hden b u‖≤
      2*(196/1875)*B/b^2+(B/b)*‖u‖+(B/2)*‖u‖^2 := by
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro p
  let A := (196/1875:ℂ)*(p:ℂ)^3
  let L := (p:ℂ)^2*continuousLinearPrimitive hK h0 (exponentialLift b u) p
  let Q := (p:ℂ)*continuousConvolution hK h0 (exponentialLift b u) (exponentialLift b u) p
  have hforce := cubic_denominator_exp_bound p B b hB hb (hBb p)
  have hlin := linear_denominator_exp_bound hK h0 B b hb u p (hBb p)
  have hquad := convolution_denominator_exp_bound hK h0 B b u u p (hBb p)
  have hsum : ‖((p:ℂ)^2-1)⁻¹‖*‖A+L+(1/2:ℂ)*Q‖≤
      (2*(196/1875)*B/b^2+(B/b)*‖u‖+(B/2)*‖u‖^2)*Real.exp (b*‖(p:ℂ)‖) := by
    have htri : ‖A+L+(1/2:ℂ)*Q‖≤‖A‖+‖L‖+(1/2:ℝ)*‖Q‖ := by
      have hh := (norm_add_le (A+L) ((1/2:ℂ)*Q)).trans
        (add_le_add (norm_add_le A L) le_rfl)
      norm_num [norm_mul, norm_div] at hh ⊢
      exact hh
    calc
      _ ≤ ‖((p:ℂ)^2-1)⁻¹‖*(‖A‖+‖L‖+(1/2:ℝ)*‖Q‖) :=
        mul_le_mul_of_nonneg_left htri (norm_nonneg _)
      _ = ‖((p:ℂ)^2-1)⁻¹‖*‖A‖+‖((p:ℂ)^2-1)⁻¹‖*‖L‖+
        (1/2:ℝ)*(‖((p:ℂ)^2-1)⁻¹‖*‖Q‖) := by ring
      _ ≤ (2*(196/1875)*B/b^2)*Real.exp (b*‖(p:ℂ)‖)+
        (B/b)*‖u‖*Real.exp (b*‖(p:ℂ)‖)+(1/2)*(B*(‖u‖*‖u‖*Real.exp (b*‖(p:ℂ)‖))) :=
        add_le_add (add_le_add hforce hlin) (mul_le_mul_of_nonneg_left hquad (by norm_num))
      _ = _ := by ring
  change ‖(Real.exp (-b*‖(p:ℂ)‖):ℂ)*((p:ℂ)^2-1)⁻¹*(A+L+(1/2:ℂ)*(p:ℂ)*
    continuousConvolution hK h0 (exponentialLift b u) (exponentialLift b u) p)‖≤_
  rw [mul_assoc (1/2:ℂ)]
  change ‖(Real.exp (-b*‖(p:ℂ)‖):ℂ)*((p:ℂ)^2-1)⁻¹*(A+L+(1/2:ℂ)*Q)‖≤_
  rw [norm_mul, norm_mul, Complex.norm_of_nonneg (Real.exp_nonneg _), mul_assoc]
  calc
    _ ≤ Real.exp (-b*‖(p:ℂ)‖)*
      ((2*(196/1875)*B/b^2+(B/b)*‖u‖+(B/2)*‖u‖^2)*Real.exp (b*‖(p:ℂ)‖)) :=
        mul_le_mul_of_nonneg_left hsum (Real.exp_nonneg _)
    _ = _ := by rw [neg_mul, Real.exp_neg]; field_simp

end WP.Analysis.PainleveBorel
