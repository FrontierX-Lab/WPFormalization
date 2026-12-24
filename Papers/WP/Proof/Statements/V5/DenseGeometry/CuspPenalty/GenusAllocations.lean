import Papers.WP.Proof.Statements.V5.DenseGeometry.CuspPenalty.GenusDefinitions
import Papers.WP.Proof.Statements.V5.DenseGeometry.CuspPenalty.EvaluationSeries
import Papers.WP.Proof.Coefficients.V5StableGenusGamma.ActualValue

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace WP.V5.DenseGeometry.GenusBridge
open Set Finset WP.RandomGeometry WP.V5.Stage1.StableGenusGamma

lemma marking_sum_ge (w : ℕ) (p : Fin w → ℕ) (hp : ∀ i, 1 ≤ p i) : w ≤ ∑i,p i := by
  simpa using Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hp i)

/-- The source's literal finite genus filter maps into the complete actual
stable fixed-total-genus family. Only positive extra terms are added. -/
theorem allocation_sum_le (P : PsiTheory) (g n h l v w N : ℕ) (p : Fin w → ℕ)
    (hg : 1 ≤ g) (hp : ∀i,1 ≤ p i) (hr : 1 ≤ l+2*v+∑i,p i)
    (hEuler : g+l+v+w=h+N+(l+2*v+∑i,p i)) (theta : ℝ)
    (hx : primitiveSaddleX g n ∈ Ioo (0 : ℝ) xCritical) :
    let x := primitiveSaddleX g n
    let r := l+2*v+∑i,p i
    let A := (n : ℝ)*parentSigma g n/(physicalP^r*x*allocationDivisor l v w p) *
      truncatedMarkedF P h r theta x * markedF P 0 1 x^l * markedF P 0 2 x^v
    allocationGenusSum P g n h l v w p theta ≤
      A*(stableGenusValue P w N p x / markedF P g 1 x) := by
  classical
  dsimp only
  let x := primitiveSaddleX g n
  let r := l+2*v+∑i,p i
  let A := (n : ℝ)*parentSigma g n/(physicalP^r*x*allocationDivisor l v w p) *
    truncatedMarkedF P h r theta x * markedF P 0 1 x^l * markedF P 0 2 x^v
  let cond := fun a : Fin w → Fin (g+1) =>
    (∀i,1 ≤ complexity (a i).val (p i)) ∧ g+l+v+w=h+(∑i,(a i).val)+r
  let S := Finset.univ.filter cond
  let f := fun a : Fin w → Fin (g+1) => fun i : Fin w =>
    (⟨min (a i).val N,Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin (N+1))
  have hs (a : Fin w → Fin (g+1)) (ha : a ∈ S) : ∑i,(a i).val=N := by
    have ht := (Finset.mem_filter.mp ha).2.2
    dsimp only [r] at ht
    omega
  have hval (a : Fin w → Fin (g+1)) (ha : a ∈ S) (i : Fin w) : (f a i).val=(a i).val := by
    have hi : (a i).val ≤ N := by
      rw [←hs a ha]
      exact Finset.single_le_sum (f := fun j : Fin w => (a j).val) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
    exact min_eq_left hi
  have hmap (a : Fin w → Fin (g+1)) (ha : a ∈ S) : f a ∈ stableGenusAllocations w N p := by
    apply (mem_stableGenusAllocations w N p (f a)).mpr
    constructor
    · simpa only [hval a ha] using hs a ha
    · intro i
      have hi := (Finset.mem_filter.mp ha).2.1 i
      rw [hval a ha]
      unfold Stable complexity at *
      omega
  have ht0 : 0 ≤ truncatedMarkedF P h r theta x := (norm_nonneg _).trans
    (EvaluationBridge.truncated_norm_le P h r hr theta x hx.1.le 0 (by simpa only [norm_zero] using hx.1.le))
  have h10 : 0 ≤ markedF P 0 1 x := (norm_nonneg _).trans
    (EvaluationBridge.marked_norm_le P 0 1 (by omega) x ⟨hx.1.le,hx.2⟩ 0 (by simpa only [norm_zero] using hx.1.le))
  have h20 : 0 ≤ markedF P 0 2 x := (norm_nonneg _).trans
    (EvaluationBridge.marked_norm_le P 0 2 (by omega) x ⟨hx.1.le,hx.2⟩ 0 (by simpa only [norm_zero] using hx.1.le))
  have hP : 0 < physicalP := by unfold physicalP;positivity
  have hdiv : 0 < allocationDivisor l v w p := by unfold allocationDivisor;positivity
  have hx0 : 0 ≤ x := hx.1.le
  have hsig : 0 ≤ parentSigma g n := Real.sqrt_nonneg _
  have hb0 : 0 ≤ (n : ℝ)*parentSigma g n/(physicalP^r*x*allocationDivisor l v w p) :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) hsig) (by positivity)
  have hA : 0 ≤ A := mul_nonneg (mul_nonneg (mul_nonneg hb0 ht0)
    (pow_nonneg h10 _)) (pow_nonneg h20 _)
  have hF : 0 < markedF P g 1 x := markedF_positive_cusp_weight P g 1 (by omega)
    (by unfold Stable;omega) x ⟨hx.1.le,hx.2⟩
  calc
    _ = ∑a : Fin w → Fin (g+1),if cond a then A*((∏i,markedF P (a i).val (p i) x)/markedF P g 1 x) else 0 := by
      unfold allocationGenusSum
      apply Finset.sum_congr rfl
      intro a _
      split_ifs with ha
      · dsimp only [allocationSaddleValue,A,x,r]
        ring
      · rfl
    _ = ∑a ∈ S,A*((∏i,markedF P (a i).val (p i) x)/markedF P g 1 x) := by
      dsimp only [S]
      rw [Finset.sum_filter]
    _ ≤ ∑a ∈ stableGenusAllocations w N p,
        A*((∏i,markedF P (a i).val (p i) x)/markedF P g 1 x) := by
      apply Finset.sum_le_sum_of_injOn f
      · intro a ha b hb he
        funext i
        apply Fin.ext
        have hi := congrArg (fun u : Fin w → Fin (N+1) => (u i).val) he
        simpa only [hval a ha,hval b hb] using hi
      · intro b hb
        obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hb
        exact hmap a ha
      · intro a ha
        apply le_of_eq
        congr 2
        apply Finset.prod_congr rfl
        intro i _
        rw [hval a ha]
      · intro a ha _hnot
        apply mul_nonneg hA
        apply div_nonneg _ hF.le
        exact Finset.prod_nonneg (fun i _ => (markedF_positive_cusp_weight P (a i).val (p i)
          (hp i) (((mem_stableGenusAllocations w N p a).mp ha).2 i) x ⟨hx.1.le,hx.2⟩).le)
    _ = _ := by rw [←Finset.mul_sum,←Finset.sum_div];rfl

/-- The source positive-complexity/Euler filter supplies all numerical
convolution hypotheses; this is derived before any sum enlargement. -/
lemma admissible_total_ge (g w : ℕ) (p : Fin w → ℕ) (a : Fin w → Fin (g+1))
    (ha : ∀i,1 ≤ complexity (a i).val (p i)) :
    w ≤ totalComplexity w (∑i,(a i).val) p := by
  have he (i : Fin w) : complexity (a i).val (p i)+2=2*(a i).val+p i := by
    have hi := ha i
    unfold complexity at *
    omega
  have hsum : (∑i,complexity (a i).val (p i))+2*w=2*(∑i,(a i).val)+∑i,p i := by
    calc
      _ = ∑i,(complexity (a i).val (p i)+2) := by
        simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id]
        omega
      _ = ∑i,(2*(a i).val+p i) := Finset.sum_congr rfl (fun i _ => he i)
      _ = _ := by rw [Finset.sum_add_distrib,←Finset.mul_sum]
  have hh : w ≤ ∑i,complexity (a i).val (p i) := by
    simpa using Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => ha i)
  unfold totalComplexity
  omega

end WP.V5.DenseGeometry.GenusBridge
