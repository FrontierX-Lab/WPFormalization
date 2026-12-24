import Papers.WP.Proof.Spectral.Chebyshev.Definitions
import Papers.WP.Proof.Spectral.Huang.Mean.WeightedExtensionObjects

noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.SmoothCertificate
open Set Filter Polynomial
open scoped Topology
open WP.V5.Task2.CriticalMoving CriticalMeanProof

lemma derivative_values_bdd (a : ℝ) (m : ℕ) (f : ℝ → ℝ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    BddAbove {v : ℝ | ∃ j : ℕ, j ≤ m ∧ ∃ x ∈ Icc 0 a, v = |iteratedDeriv j f x|} := by
  have hc : IsCompact (⋃ j : Fin (m+1), (fun x : ℝ => |iteratedDeriv (j:ℕ) f x|) '' Icc 0 a) :=
    isCompact_iUnion (fun j => isCompact_Icc.image
      ((hf.continuous_iteratedDeriv (j:ℕ) (by simp)).abs))
  apply hc.bddAbove.mono
  rintro v ⟨j,hj,x,hx,rfl⟩
  exact mem_iUnion.mpr ⟨⟨j,Nat.lt_succ_of_le hj⟩,x,hx,rfl⟩

lemma deriv_le_norm (a : ℝ) (m : ℕ) (f : ℝ → ℝ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (j : ℕ) (hj : j ≤ m) (x : ℝ) (hx : x ∈ Icc 0 a) :
    |iteratedDeriv j f x| ≤ compactDerivativeNorm a m f := by
  exact le_csSup (derivative_values_bdd a m f hf) ⟨j,hj,x,hx,rfl⟩

lemma norm_nonneg (a : ℝ) (ha : 0 ≤ a) (m : ℕ) (f : ℝ → ℝ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) : 0 ≤ compactDerivativeNorm a m f :=
  (abs_nonneg _).trans (deriv_le_norm a m f hf 0 (Nat.zero_le _) 0 ⟨le_rfl,ha⟩)

lemma abs_le_zero_norm (a : ℝ) (f : ℝ → ℝ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (x : ℝ) (hx : x ∈ Icc 0 a) :
    |f x| ≤ compactDerivativeNorm a 0 f := by
  simpa only [iteratedDeriv_zero] using deriv_le_norm a 0 f hf 0 le_rfl x hx

lemma norm_jetBound (a : ℝ) (ha : 0 ≤ a) (m : ℕ) (f : ℝ → ℝ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    JetBound m a f (compactDerivativeNorm a m f) :=
  ⟨norm_nonneg a ha m f hf,fun j hj x hx => deriv_le_norm a m f hf j hj x hx⟩

lemma truncation_natDegree (a : ℝ) (f : ℝ → ℝ) (Q : ℕ) :
    (shiftedChebyshevTruncation a f Q).natDegree ≤ Q-1 := by
  unfold shiftedChebyshevTruncation
  apply natDegree_sum_le_of_forall_le
  intro j hj
  apply (natDegree_C_mul_le _ _).trans
  apply natDegree_comp_le.trans
  have hlin : (Polynomial.C (2/a)*Polynomial.X-Polynomial.C 1 : Polynomial ℝ).natDegree≤1 := by
    apply (natDegree_sub_le _ _).trans
    exact max_le ((natDegree_C_mul_le _ _).trans (by simp)) (by simp)
  rw [Chebyshev.natDegree_T,Int.natAbs_natCast]
  calc
    j*(Polynomial.C (2/a)*Polynomial.X-Polynomial.C 1 : Polynomial ℝ).natDegree≤j*1 := Nat.mul_le_mul_left _ hlin
    _ ≤ Q-1 := by have h:=Finset.mem_range.mp hj;omega

lemma times_X_natDegree (a : ℝ) (f : ℝ → ℝ) (Q : ℕ) (hQ : 1≤Q) :
    (Polynomial.X*shiftedChebyshevTruncation a f Q).natDegree ≤ Q := by
  have h := (natDegree_mul_le (p := Polynomial.X) (q := shiftedChebyshevTruncation a f Q))
  have ht:=truncation_natDegree a f Q
  simp only [natDegree_X] at h
  omega

end WP.V5.Spectral.SmoothCertificate
