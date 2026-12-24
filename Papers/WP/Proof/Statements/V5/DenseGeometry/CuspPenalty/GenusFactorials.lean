import Papers.WP.Proof.Statements.V5.DenseGeometry.CuspPenalty.Factorials
import Papers.WP.Proof.Coefficients.V5StableParentProfile.GammaRatio

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace WP.V5.DenseGeometry.GenusBridge
open WP.TightSeparating WP.V5.Stage1.StableGenusGamma WP.V5.Stage1.StableParentProfile

lemma full_factorial_ratio (l q H w D : ℕ) (hq : 1 ≤ q) (hw : 1 ≤ w)
    (hwq : w ≤ q) (hlq : 3 ≤ l+q) (hDw : w ≤ D) (hDq : D+q=H+2) :
    Real.Gamma (((l+q-2 : ℕ) : ℝ)+1) * Real.Gamma (((D-w : ℕ) : ℝ)+1) /
      ((l.factorial : ℝ)*Real.Gamma ((H : ℝ)+1)) ≤ (2 : ℝ)^(l+q-2) := by
  have he : D-w=H+2-q-w := by omega
  have hr : Real.Gamma (((l+q-2 : ℕ) : ℝ)+1) * Real.Gamma (((D-w : ℕ) : ℝ)+1) /
      ((l.factorial : ℝ)*Real.Gamma ((H : ℝ)+1)) = cuspPenaltyFactorialRatio l q H w := by
    simp only [Real.Gamma_nat_eq_factorial,cuspPenaltyFactorialRatio,he]
  rw [hr]
  by_cases hq2 : 2 ≤ q
  · have hh := cusp_penalty_factorials_proved.1 l q H w hq2 hw hlq (by omega)
    exact hh.2.1.trans hh.2.2
  · have hq1 : q=1 := by omega
    have hw1 : w=1 := by omega
    rw [hq1,hw1,cusp_penalty_factorials_proved.2 l H (by omega)]
    calc
      _ ≤ 1 := (div_le_iff₀ (by exact_mod_cast (show 0<l by omega) : (0 : ℝ)<l)).mpr
        (by simpa only [one_mul] using (show (1 : ℝ) ≤ l by exact_mod_cast (show 1≤l by omega)))
      _ ≤ _ := one_le_pow₀ (by norm_num)

/-- Exact Euler identity gives a linear bound on the squared extra root;
all endpoint cases D=w and q=1 are included. -/
lemma root_factor_bound (H D q w : ℕ) (hq : 1 ≤ q) (hw : 1 ≤ w)
    (hDw : w ≤ D) (hDq : D+q=H+2) :
    Real.sqrt ((H : ℝ)+1) / Real.sqrt (D : ℝ) * Real.sqrt (w : ℝ) ≤
      (2 : ℝ)^(q+w) := by
  have hDp : (0 : ℝ)<D := by exact_mod_cast (show 0<D by omega)
  have hwD : (w : ℝ) ≤ D := by exact_mod_cast hDw
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hsum : (D : ℝ)+(q : ℝ)=(H : ℝ)+2 := by exact_mod_cast hDq
  have hb : ((H : ℝ)+1)*(w : ℝ)/(D : ℝ) ≤ ((q+w : ℕ) : ℝ) := by
    apply (div_le_iff₀ hDp).mpr
    have hm := mul_le_mul_of_nonneg_left hwD (sub_nonneg.mpr hq1)
    simp only [Nat.cast_add]
    nlinarith
  calc
    _ = Real.sqrt (((H : ℝ)+1)*(w : ℝ)/(D : ℝ)) := by
      rw [Real.sqrt_div (by positivity),Real.sqrt_mul (by positivity)]
      ring
    _ ≤ Real.sqrt ((q+w : ℕ) : ℝ) := Real.sqrt_le_sqrt hb
    _ ≤ ((q+w : ℕ) : ℝ) := by
      have ht : (1 : ℝ) ≤ ((q+w : ℕ) : ℝ) := by exact_mod_cast (show 1≤q+w by omega)
      exact Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩
    _ ≤ _ := by exact_mod_cast (q+w).lt_two_pow_self.le

/-- Combine the already proved full genus convolution with the exact source
factorial ratio. Neither a genus estimate nor the exceptional q=1 case is assumed. -/
theorem central_gamma_factorial_bound (g h l v w N : ℕ) (p : Fin w → ℕ)
    (hg : 2 ≤ g) (hw : 1 ≤ w) (hp : ∀ i, 1 ≤ p i)
    (hd : 1 ≤ complexity h (l+2*v+∑i,p i))
    (hEuler : g+l+v+w=h+N+(l+2*v+∑i,p i))
    (hDw : w ≤ totalComplexity w N p) :
    (Real.Gamma ((complexity h (l+2*v+∑i,p i) : ℝ)+1) / (l.factorial : ℝ)) *
        (genusGammaSum w N p / gammaWeight (complexity g 1)) ≤
      (2 : ℝ)^((2*(h+v)+∑i,p i)+w) * (3 : ℝ)^w *
        cuspPenaltyFactorialRatio l (2*(h+v)+∑i,p i) (2*g-2) w := by
  let d := complexity h (l+2*v+∑i,p i)
  let q := 2*(h+v)+∑i,p i
  let H := 2*g-2
  let D := totalComplexity w N p
  have hwp : w ≤ ∑i,p i := by simpa using Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hp i)
  have hq : 1 ≤ q := by dsimp [q];omega
  have hwq : w ≤ q := by dsimp [q];omega
  have hDq : D+q=H+2 := by dsimp [D,q,H] at *;unfold totalComplexity at *;omega
  have hdl : d=l+q-2 := by dsimp [d,q];unfold complexity;omega
  have hlq : 3 ≤ l+q := by omega
  have hH : complexity g 1=H+1 := by dsimp [H];unfold complexity;omega
  have hratio := shifted_gamma_ratio_bound w N p (complexity g 1)
    (by unfold complexity;omega) (by omega)
  have hcentral : 0 ≤ Real.Gamma ((d : ℝ)+1)/(l.factorial : ℝ) :=
    div_nonneg (Real.Gamma_pos_of_pos (by positivity)).le (by positivity)
  have hm := mul_le_mul_of_nonneg_left hratio hcentral
  have hroot := root_factor_bound H D q w hq hw hDw hDq
  have hfact : Real.Gamma ((d:ℝ)+1)*Real.Gamma (((D-w:ℕ):ℝ)+1) /
      ((l.factorial:ℝ)*Real.Gamma ((H:ℝ)+1)) = cuspPenaltyFactorialRatio l q H w := by
    simp only [Real.Gamma_nat_eq_factorial,cuspPenaltyFactorialRatio,hdl,
      show D-w=H+2-q-w by omega]
  calc
    _ ≤ (Real.Gamma ((d : ℝ)+1)/(l.factorial : ℝ)) *
        ((Real.sqrt (complexity g 1 : ℝ)/Real.sqrt (D : ℝ)) *
          (Real.sqrt (w : ℝ)*(3 : ℝ)^w) * ((D-w).factorial : ℝ) /
            ((complexity g 1-1).factorial : ℝ)) := hm
    _ = (Real.sqrt ((H : ℝ)+1)/Real.sqrt (D : ℝ)*Real.sqrt (w : ℝ)) *
        (3 : ℝ)^w *
        (Real.Gamma ((d : ℝ)+1)*Real.Gamma (((D-w : ℕ) : ℝ)+1) /
          ((l.factorial : ℝ)*Real.Gamma ((H : ℝ)+1))) := by
      rw [hH]
      simp only [Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel,Real.Gamma_nat_eq_factorial]
      ring
    _ ≤ (2 : ℝ)^(q+w)*(3 : ℝ)^w*cuspPenaltyFactorialRatio l q H w := by
      rw [hfact]
      have hratio₀ : 0 ≤ cuspPenaltyFactorialRatio l q H w := by
        unfold cuspPenaltyFactorialRatio
        positivity
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hroot (by positivity)) hratio₀

/-- The coarse source bound used after discarding the unneeded factorial
improvement in the large-boundary sector. -/
theorem central_gamma_bound (g h l v w N : ℕ) (p : Fin w → ℕ)
    (hg : 2 ≤ g) (hw : 1 ≤ w) (hp : ∀ i, 1 ≤ p i)
    (hd : 1 ≤ complexity h (l+2*v+∑i,p i))
    (hEuler : g+l+v+w=h+N+(l+2*v+∑i,p i))
    (hDw : w ≤ totalComplexity w N p) :
    (Real.Gamma ((complexity h (l+2*v+∑i,p i) : ℝ)+1) / (l.factorial : ℝ)) *
        (genusGammaSum w N p / gammaWeight (complexity g 1)) ≤
      (2 : ℝ)^(complexity h (l+2*v+∑i,p i) + (2*(h+v)+∑i,p i) + w) * (3 : ℝ)^w := by
  let d := complexity h (l+2*v+∑i,p i)
  let q := 2*(h+v)+∑i,p i
  let H := 2*g-2
  let D := totalComplexity w N p
  have hwp : w ≤ ∑i,p i := by simpa using Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hp i)
  have hq : 1 ≤ q := by dsimp [q];omega
  have hwq : w ≤ q := by dsimp [q];omega
  have hDq : D+q=H+2 := by dsimp [D,q,H] at *;unfold totalComplexity at *;omega
  have hdl : d=l+q-2 := by dsimp [d,q];unfold complexity;omega
  have hlq : 3 ≤ l+q := by omega
  have hf := full_factorial_ratio l q H w D hq hw hwq hlq hDw hDq
  rw [←hdl] at hf
  have hratio : cuspPenaltyFactorialRatio l q H w ≤ (2:ℝ)^d := by
    simpa only [Real.Gamma_nat_eq_factorial,cuspPenaltyFactorialRatio,
      show D-w=H+2-q-w by omega,←hdl] using hf
  refine (central_gamma_factorial_bound g h l v w N p hg hw hp hd hEuler hDw).trans ?_
  change (2:ℝ)^(q+w)*(3:ℝ)^w*cuspPenaltyFactorialRatio l q H w ≤ (2:ℝ)^(d+q+w)*(3:ℝ)^w
  calc
    _ ≤ (2:ℝ)^(q+w)*(3:ℝ)^w*(2:ℝ)^d := by gcongr
    _ = _ := by rw [pow_add,pow_add,pow_add];ring

end WP.V5.DenseGeometry.GenusBridge
