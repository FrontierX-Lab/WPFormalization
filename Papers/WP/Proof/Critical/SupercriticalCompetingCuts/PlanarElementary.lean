import Papers.WP.Proof.Volumes.VolumeContraction
import Papers.WP.Proof.Volumes.FixedGenusNormalization
import Papers.WP.Proof.RandomGeometry.PrimitiveCoefficientRatio

noncomputable section
set_option autoImplicit false
open Set Filter
open scoped Classical BigOperators Topology
namespace WP.V5.CompetingCuts
open WP WP.External WP.RandomGeometry

/-- Exact finite genus-to-cusp trade, with no growing-r asymptotic assumed. -/
theorem iterated_volume_contraction (P : PsiTheory) (g n k : ℕ)
    (hn : 2 ≤ n) (hk : k < g) :
    volumeModel P (g-k) (n+2*k) ≤ volumeModel P g n := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hs := volume_cusp_contraction_proved P (g-k) (n+2*k) (by omega) (by omega)
    have hg : g-(k+1)=(g-k)-1 := by omega
    have hn' : n+2*(k+1)=n+2*k+2 := by omega
    rw [hg,hn']
    exact hs.trans (ih (by omega))

lemma factorial_cross_monotone (m n k : ℕ) (hmn : m ≤ n) :
    n.factorial*(m+k).factorial ≤ m.factorial*(n+k).factorial := by
  have hr : (m+1).ascFactorial k ≤ (n+1).ascFactorial k := by
    rw [Nat.ascFactorial_eq_prod_range,Nat.ascFactorial_eq_prod_range]
    exact Finset.prod_le_prod (fun i _ => by omega)
  calc
    _ = n.factorial*(m.factorial*(m+1).ascFactorial k) := by rw [Nat.factorial_mul_ascFactorial]
    _ ≤ n.factorial*(m.factorial*(n+1).ascFactorial k) := by gcongr
    _ = _ := by rw [←Nat.factorial_mul_ascFactorial];ring

/-- The complete rising-factorial quotient has the needed UNIFORM r loss;
no factor depending exponentially on the cusp allocation a is introduced. -/
lemma planar_factorial_quotient_bound (n a r : ℕ) (ha : a ≤ n) (hr : 2 ≤ r) :
    (n.choose a:ℝ)*((n-a+r-1).factorial:ℝ)/((n+2*r-3).factorial:ℝ) ≤
      1/((a.factorial:ℝ)*((n:ℝ)+(r:ℝ))^(r-2)) := by
  have he := factorial_cross_monotone (n-a) n (r-1) (Nat.sub_le _ _)
  have heR : (n.factorial:ℝ)*((n-a+(r-1)).factorial:ℝ) ≤
      ((n-a).factorial:ℝ)*((n+(r-1)).factorial:ℝ) := by exact_mod_cast he
  have hfac (i : ℕ) : (0:ℝ) < i.factorial := by positivity
  have hnId : n-a+(r-1)=n-a+r-1 := by omega
  have hdId : n+(r-1)+(r-2)=n+2*r-3 := by omega
  have hb := (WP.FixedGenus.factorial_ratio_polynomial_bounds (n+(r-1)) (r-2)).2
  have hnCast : ((n+(r-1):ℕ):ℝ)+1=(n:ℝ)+(r:ℝ) := by
    rw [Nat.cast_add,Nat.cast_sub (by omega : 1 ≤ r),Nat.cast_one]
    ring
  rw [hdId,hnCast] at hb
  rw [Nat.cast_choose ℝ ha]
  have hfirst : (n.factorial:ℝ)/((a.factorial:ℝ)*((n-a).factorial:ℝ))*
      ((n-a+r-1).factorial:ℝ)/((n+2*r-3).factorial:ℝ) ≤
      (1/(a.factorial:ℝ))*(((n+(r-1)).factorial:ℝ)/((n+2*r-3).factorial:ℝ)) := by
    rw [hnId] at heR
    have hs := div_le_div_of_nonneg_right heR
      (show 0 ≤ (a.factorial:ℝ)*((n-a).factorial:ℝ)*((n+2*r-3).factorial:ℝ) by positivity)
    convert hs using 1 <;> field_simp
  exact hfirst.trans (by
    convert mul_le_mul_of_nonneg_left hb (show 0 ≤ 1/(a.factorial:ℝ) by positivity) using 1
    ring)

end WP.V5.CompetingCuts
