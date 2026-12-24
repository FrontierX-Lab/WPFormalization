import Papers.WP.Proof.Coefficients.V5CuspEndpointScales.StableMarkUniformBand

/-! The original stable coefficient convolution after restricting the
non-root components to finite positive-mass windows. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace WP.V5.Stage1.CuspEndpoint
open Set WP.Analysis WP.RandomGeometry
open WP.V5.Stage1.GraphCoefficient WP.V5.Stage1.BoundaryGraph
open scoped BigOperators

private theorem coefficient_cauchy_window_le
    (B A : PowerSeries ℝ) (x : ℝ) (hx : 0 ≤ x) (n : ℕ) (C W : ℝ)
    (hB0 : ∀ j, 0 ≤ PowerSeries.coeff j B)
    (hB : HasSum (fun j => PowerSeries.coeff j B*x^j) W)
    (hWindow : ∀ j, PowerSeries.coeff j B ≠ 0 →
      j ≤ n ∧ C ≤ PowerSeries.coeff (n-j) A*x^(n-j)) :
    C*W ≤ PowerSeries.coeff n (B*A)*x^n := by
  have he : (∑' j, PowerSeries.coeff j B*x^j) =
      ∑ j ∈ Finset.range (n+1), PowerSeries.coeff j B*x^j := by
    apply tsum_eq_sum
    intro j hj
    have hzero : PowerSeries.coeff j B = 0 :=
      Classical.byContradiction (fun hn => hj (Finset.mem_range.mpr (by
        have := (hWindow j hn).1
        omega)))
    rw [hzero,zero_mul]
  have hW : W = ∑ j ∈ Finset.range (n+1), PowerSeries.coeff j B*x^j := hB.tsum_eq.symm.trans he
  rw [hW,Finset.mul_sum,PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j hj
  by_cases hj0 : PowerSeries.coeff j B = 0
  · simp [hj0]
  · obtain ⟨hjn,hBound⟩ := hWindow j hj0
    have hPow : x^j*x^(n-j) = x^n := by rw [←pow_add,Nat.add_sub_of_le hjn]
    calc
      _ ≤ (PowerSeries.coeff j B*x^j)*(PowerSeries.coeff (n-j) A*x^(n-j)) := by
        rw [mul_comm C]
        exact mul_le_mul_of_nonneg_left hBound (mul_nonneg (hB0 j) (pow_nonneg hx j))
      _ = (PowerSeries.coeff j B*PowerSeries.coeff (n-j) A)*(x^j*x^(n-j)) := by ring
      _ = _ := by rw [hPow]

/-- A finite positive-mass window on each complementary factor gives the
corresponding lower bound for the actual stable product coefficient. The
centering requirement is solely a scalar bound for the distinguished
root at the remaining cusp index. -/
theorem actual_stable_cusp_coefficient_of_complement_windows
    (P : PsiTheory) {w : ℕ} (g p : Fin w → ℕ) (hp : ∀ i, 1 ≤ p i)
    (i₀ : Fin w) (J : Fin w → Finset ℕ) (x : ℝ) (hx : x ∈ Ioo (0:ℝ) xCritical)
    (n : ℕ) (q : ℝ)
    (hRoot : ∀ d : Fin w → ℕ, (∀ i ≠ i₀, d i ∈ J i) →
      let m := ∑ i ∈ Finset.univ.erase i₀,d i
      m ≤ n ∧ q ≤ cuspMass P (g i₀) (p i₀) (n-m) x) :
    let S := Finset.univ.erase i₀
    q*(∏ i ∈ S, ∑ j ∈ J i, cuspMass P (g i) (p i) j x)*
      (∏ i, markedF P (g i) (p i) x) ≤
      PowerSeries.coeff n (∏ i, cuspSeries P (g i) (p i))*x^n := by
  classical
  intro S
  let A (i : Fin w) := cuspSeries P (g i) (p i)
  let F (i : Fin w) := markedF P (g i) (p i) x
  let T (i : Fin w) := PowerSeries.mk (fun j =>
    if j ∈ J i then PowerSeries.coeff j (A i) else 0)
  let B := ∏ i ∈ S,T i
  let C := ∏ i ∈ S,A i
  let value (i : Fin w) := ∑ j ∈ J i, PowerSeries.coeff j (A i)*x^j
  have hA (i j) : 0 ≤ PowerSeries.coeff j (A i) := by
    simpa only [A,cuspSeries,PowerSeries.coeff_mk] using
      ((marked_positiveJets P (g i) (p i) (hp i)).coefficient_nonneg j).1
  have hT (i j) : 0 ≤ PowerSeries.coeff j (T i) := by
    simp only [T,PowerSeries.coeff_mk]
    split <;> first | exact hA i j | exact le_rfl
  have hAT (i j) : PowerSeries.coeff j (T i) ≤ PowerSeries.coeff j (A i) := by
    simp only [T,PowerSeries.coeff_mk]
    split <;> first | exact le_rfl | exact hA i j
  have hB0 := coeff_prod_nonnegative S T (fun i _ => hT i)
  have hBC := coeff_prod_mono S T A (fun i _ => hT i) (fun i _ => hA i)
    (fun i _ => hAT i)
  have hTSum (i : Fin w) : HasSum (fun j => PowerSeries.coeff j (T i)*x^j) (value i) := by
    have hzero (j) (hj : j ∉ J i) : PowerSeries.coeff j (T i)*x^j = 0 := by
      simp [T,PowerSeries.coeff_mk,hj]
    have hs : Summable (fun j : ℕ => PowerSeries.coeff j (T i)*x^j) :=
      summable_of_ne_finset_zero hzero
    have hv : (∑' j, PowerSeries.coeff j (T i)*x^j) = value i := by
      rw [tsum_eq_sum hzero]
      apply Finset.sum_congr rfl
      intro j hj
      simp only [T,PowerSeries.coeff_mk,hj,ite_true]
    simpa only [hv] using hs.hasSum
  have hSum := formal_product_hasSum S T value x hx.1.le (fun i _ => hT i) (fun i _ => hTSum i)
  have hF (i) : 0 < F i := marked_real_positive P (g i) (p i) (hp i) x hx
  have hWindow (j : ℕ) (hj : PowerSeries.coeff j B ≠ 0) :
      j ≤ n ∧ q*F i₀ ≤ PowerSeries.coeff (n-j) (A i₀)*x^(n-j) := by
    obtain ⟨d,hd,hProd⟩ : ∃ d ∈ Finset.finsuppAntidiag S j,
        (∏ i ∈ S, PowerSeries.coeff (d i) (T i)) ≠ 0 := by
      by_contra! hb
      change PowerSeries.coeff j (∏ i ∈ S,T i) ≠ 0 at hj
      rw [PowerSeries.coeff_prod,Finset.sum_eq_zero hb] at hj
      exact hj rfl
    have hD (i : Fin w) (hi : i ≠ i₀) : d i ∈ J i := by
      by_contra h
      have hm : i ∈ S := by simp [S,hi]
      exact hProd (Finset.prod_eq_zero hm (by simp [T,h]))
    have he : (∑ i ∈ S,d i) = j := (Finset.mem_finsuppAntidiag.mp hd).1
    have hr := hRoot (⇑d) hD
    dsimp only at hr
    change (∑ i ∈ S,d i) ≤ n ∧ q ≤ cuspMass P (g i₀) (p i₀) (n-(∑ i ∈ S,d i)) x at hr
    rw [he] at hr
    refine ⟨hr.1,?_⟩
    apply (le_div_iff₀ (hF i₀)).mp
    simpa only [A,cuspSeries,PowerSeries.coeff_mk,cuspMass,F] using hr.2
  have hLower := coefficient_cauchy_window_le B (A i₀) x hx.1.le n (q*F i₀)
    (∏ i ∈ S,value i) hB0 hSum hWindow
  have hProd : C*A i₀ = ∏ i,A i := Finset.prod_erase_mul _ _ (Finset.mem_univ i₀)
  have hEval (i) : value i = (∑ j ∈ J i, cuspMass P (g i) (p i) j x)*F i := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j hj
    dsimp only [value,A,F,cuspMass,cuspSeries,PowerSeries.coeff_mk]
    rw [div_mul_cancel₀ _ (hF i).ne',PowerSeries.coeff_mk]
  calc
    _ = (q*F i₀)*(∏ i ∈ S,value i) := by
      simp_rw [hEval]
      rw [Finset.prod_mul_distrib]
      change q*(∏ i ∈ S, ∑ j ∈ J i, cuspMass P (g i) (p i) j x)*(∏ i, F i) = _
      rw [←Finset.prod_erase_mul Finset.univ F (Finset.mem_univ i₀)]
      ring
    _ ≤ PowerSeries.coeff n (B*A i₀)*x^n := hLower
    _ ≤ PowerSeries.coeff n (C*A i₀)*x^n := mul_le_mul_of_nonneg_right
      (coeff_mul_mono B (A i₀) C (A i₀) (hA i₀)
        (coeff_prod_nonnegative S A (fun i _ => hA i)) hBC (fun _ => le_rfl) n)
      (pow_nonneg hx.1.le _)
    _ = _ := by rw [hProd]

end WP.V5.Stage1.CuspEndpoint
