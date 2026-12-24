import Papers.WP.Proof.Spectral.ActualMovingTests.ActualNorm
import Papers.WP.Proof.Spectral.V5MultiplierStatements
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace WP.V5.Spectral.ActualMovingTests
open Set Polynomial
open WP.V5.Task2.CriticalMoving WP.V5.Spectral.MultiplierProperties

/-- Source r_Q: the SAME shifted truncation of the actual lawful xi_c. -/
def actualChebyshevR (b : HuangMultiplier) (φ : ℝ → ℝ) (c : ℝ) (Q : ℕ) : Polynomial ℝ :=
  shiftedChebyshevTruncation b.endpoint (lawfulXi b φ c) Q

/-- Source v_Q=x*r_Q. -/
def actualChebyshevV (b : HuangMultiplier) (φ : ℝ → ℝ) (c : ℝ) (Q : ℕ) : Polynomial ℝ :=
  X*actualChebyshevR b φ c Q

lemma actualChebyshevV_coeff_zero (b : HuangMultiplier) (φ : ℝ → ℝ) (c : ℝ) (Q : ℕ) :
    (actualChebyshevV b φ c Q).coeff 0=0 := by simp [actualChebyshevV]

lemma actualChebyshevV_eval (b : HuangMultiplier) (φ : ℝ → ℝ) (c x : ℝ) (Q : ℕ) :
    (actualChebyshevV b φ c Q).eval x=x*(actualChebyshevR b φ c Q).eval x := by
  simp only [actualChebyshevV,eval_mul,eval_X]

lemma actualChebyshevR_natDegree (b : HuangMultiplier) (φ : ℝ → ℝ) (c : ℝ) (Q : ℕ) :
    (actualChebyshevR b φ c Q).natDegree≤Q-1 := by
  unfold actualChebyshevR shiftedChebyshevTruncation
  apply natDegree_sum_le_of_forall_le
  intro j hj
  apply (natDegree_C_mul_le _ _).trans
  apply natDegree_comp_le.trans
  have hlin : (C (2/b.endpoint)*X-C 1:Polynomial ℝ).natDegree≤1 := by
    apply (natDegree_sub_le _ _).trans
    exact max_le ((natDegree_C_mul_le _ _).trans (by simp)) (by simp)
  rw [Chebyshev.natDegree_T,Int.natAbs_natCast]
  calc
    j*(C (2/b.endpoint)*X-C 1:Polynomial ℝ).natDegree ≤ j*1 := Nat.mul_le_mul_left j hlin
    _ ≤ Q-1 := by have hh := Finset.mem_range.mp hj;omega

lemma actualChebyshevV_natDegree (b : HuangMultiplier) (φ : ℝ → ℝ) (c : ℝ) {Q : ℕ}
    (hQ : 1≤Q) : (actualChebyshevV b φ c Q).natDegree≤Q := by
  apply natDegree_mul_le.trans
  have hh := actualChebyshevR_natDegree b φ c Q
  simp only [natDegree_X]
  omega

/-- Actual K.2 finite-Q error: same b/phi/c/xi/r_Q, and C selected BEFORE
both c and Q. The exact source c exponent and all K,m>=0 are retained. -/
lemma actual_chebyshev_bound (b : HuangMultiplier) (φ : ℝ → ℝ)
    (hφ : ContDiffOn ℝ (⊤:ℕ∞) φ (Ici 0))
    (hgap : ∃ a : ℝ, 0<a ∧ ∀ t : ℝ, 0≤t → t<a → φ t=0)
    (htail : HasCompactSupport φ ∨ ∃ T V : ℝ, ∀ t : ℝ, T≤t → φ t=V) (K m : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∀ c ∈ Ioc (0:ℝ) 1, ∀ Q : ℕ, 1≤Q →
      compactDerivativeNorm b.endpoint m
        (fun x => (actualChebyshevR b φ c Q).eval x-lawfulXi b φ c x) ≤
          C*(Q:ℝ)^(-(K:ℤ))*c^(-(2*(K+2*m+2):ℕ):ℤ) := by
  obtain ⟨a,ha,hzero⟩ := hgap
  have hall := lawfulXi_uniform_compactDerivativeNorm b φ hφ ⟨a,ha,hzero⟩ htail
  choose M hM using hall
  apply moving_chebyshev_bound b.endpoint ((by norm_num : (0:ℝ)<1).trans (endpoint_gt_one b))
    (lawfulXi b φ) M
  · intro c hc
    exact lawfulXi_contDiff b φ a c ha hc.1 hzero hφ
  · intro r c hc
    have hb := (hM r).2 c hc
    simpa only [zpow_neg,zpow_natCast,div_eq_mul_inv] using hb

#print axioms actualChebyshevR
#print axioms actualChebyshevV
#print axioms actualChebyshevR_natDegree
#print axioms actualChebyshevV_natDegree
#print axioms actual_chebyshev_bound
end WP.V5.Spectral.ActualMovingTests
