import Papers.WP.Proof.Statements.V5.DenseGeometry.CuspPenalty.PositiveGenusCoefficients
import Papers.WP.Proof.Volumes.PointMassProof
import Papers.WP.Proof.Coefficients.V5GraphCoefficient.Normalization
import Papers.WP.Proof.RandomGeometry.PrimitiveCoefficientRatio

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace WP.V5.DenseGeometry.PositiveGenus
open Set Filter WP.Analysis WP.V5.Stage1.GraphCoefficient WP.PositiveConvolution
open scoped Topology

lemma untilted_large_component_mass (P : PsiTheory) :
    ∃ C : ℝ, 0 < C ∧ ∀ g i j r : ℕ, 17 ≤ g →
      1 ≤ i → 1 ≤ j → 1 ≤ r → i+j+r=g+1 →
      complexity i r ≤ complexity j r → ∀ x ∈ Ioo (0:ℝ) xCritical, ∀ k : ℕ,
      realCoeff (iteratedDeriv r (Phi P j)) k*x^k/markedF P j r x ≤
        C/Real.sqrt ((complexity g 1:ℝ)*euler Psi x) := by
  obtain ⟨C,hC,hbound⟩ := point_mass_bound_proof P (1/4) (by norm_num)
  refine ⟨C,hC,?_⟩
  intro g i j r hg hi hj hr he hord x hx k
  have hsum : complexity i r+complexity j r=2*g-2 := by unfold complexity;omega
  have hpar : complexity g 1=2*g-1 := by unfold complexity;omega
  have hlarge : 16 ≤ complexity j r := by omega
  have hquarter : (1/4:ℝ)*(complexity g 1:ℝ) ≤ complexity j r := by
    have hh : 2*g-2 ≤ 2*complexity j r := by omega
    have hhR : ((2*g-2:ℕ):ℝ) ≤ (2*complexity j r:ℕ) := by exact_mod_cast hh
    simp only [Nat.cast_sub (by omega : 2≤2*g),Nat.cast_mul,Nat.cast_ofNat] at hhR
    rw [hpar,Nat.cast_sub (by omega),Nat.cast_mul]
    norm_num
    have hgR : (17:ℝ) ≤ g := by exact_mod_cast hg
    linarith
  have hR := residual_positive_real P j r hr x hx
  have hb := hbound (complexity g 1) (complexity j r) (by unfold complexity;omega)
    hlarge hquarter x hx (convolutionR P j r)
    (fun z hz => convolutionR_analyticAt_disk P j r z (by simpa using hz))
    ((residual_positiveJets P j r hr).coefficient_nonneg) hR.1 hR.2
    (fun z hz => analytic_ball_hasSum _ xCritical xCritical_pos_parameter
      (convolutionR_analyticAt_disk P j r) z hz) k
  have heq : (fun z => universalV P z^(complexity j r)*convolutionR P j r z)
      =ᶠ[𝓝 (0:ℂ)] iteratedDeriv r (Phi P j) := by
    filter_upwards [Metric.ball_mem_nhds (0:ℂ) xCritical_pos_parameter] with z hz
    exact (marked_exact_factorization P j r z (by simpa using hz)).symm
  have hc := congrArg Complex.re (coeff_congr_of_eventuallyEq _ _ heq k)
  change realCoeff _ k=realCoeff _ k at hc
  rw [hc,←marked_exact_factorization P j r (x:ℂ)
    (by simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx.1] using hx.2)] at hb
  exact hb

lemma marked_real_hasSum (P : PsiTheory) (i r : ℕ) (t : ℝ) (ht : t ∈ Ioo (0:ℝ) xCritical) :
    HasSum (fun a : ℕ => realCoeff (iteratedDeriv r (Phi P i)) a*t^a) (markedF P i r t) := by
  have h := Complex.reCLM.hasSum (marked_generating_hasSum P i r (t:ℂ)
    (by simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht.1] using ht.2))
  simpa only [←Complex.ofReal_pow,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,sub_zero,realCoeff,markedF,Complex.reCLM_apply] using h

lemma tilted_convolution_mass (P : PsiTheory) (i j r n : ℕ) (hr : 1 ≤ r)
    (x v σ C : ℝ) (hx : x ∈ Ioo (0:ℝ) xCritical)
    (ht : x*Real.exp v ∈ Ioo (0:ℝ) xCritical) (hσ : 0 < σ) (hC : 0 ≤ C)
    (hb : ∀ k : ℕ, realCoeff (iteratedDeriv r (Phi P j)) k*x^k/markedF P j r x ≤ C/σ) :
    σ*(realCoeff (fun z => iteratedDeriv r (Phi P i) ((Real.exp v:ℂ)*z)*
      iteratedDeriv r (Phi P j) z) n*x^n /
        (markedF P i r (x*Real.exp v)*markedF P j r x)) ≤ C := by
  have hA : 0 < markedF P i r (x*Real.exp v) := marked_real_positive P i r hr _ ht
  have hB : 0 < markedF P j r x := marked_real_positive P j r hr x hx
  have hnon (a : ℕ) : 0 ≤ realCoeff (iteratedDeriv r (Phi P i)) a*(x*Real.exp v)^a :=
    mul_nonneg ((marked_positiveJets P i r hr).coefficient_nonneg a).1 (pow_nonneg ht.1.le _)
  have hs := marked_real_hasSum P i r _ ht
  have hsum := hs.summable.sum_le_tsum (Finset.range (n+1)) (fun a _ => hnon a)
  rw [hs.tsum_eq] at hsum
  have hbk (k : ℕ) : σ*(realCoeff (iteratedDeriv r (Phi P j)) k*x^k) ≤ C*markedF P j r x := by
    have h := (le_div_iff₀ hσ).mp (hb k)
    have h' : σ*(realCoeff (iteratedDeriv r (Phi P j)) k*x^k)/markedF P j r x ≤ C := by
      convert h using 1 <;> ring
    exact (div_le_iff₀ hB).mp h'
  have hterm (a : ℕ) (ha : a ∈ Finset.range (n+1)) :
      σ*(realCoeff (iteratedDeriv r (Phi P i)) a*
        realCoeff (iteratedDeriv r (Phi P j)) (n-a)*Real.exp (v*(a:ℝ)))*x^n ≤
      (C*markedF P j r x)*(realCoeff (iteratedDeriv r (Phi P i)) a*(x*Real.exp v)^a) := by
    have hle := mul_le_mul_of_nonneg_left (hbk (n-a)) (hnon a)
    have hap : a ≤ n := by have h:=Finset.mem_range.mp ha;omega
    have hp : x^n=x^a*x^(n-a) := by rw [←pow_add,Nat.add_sub_of_le hap]
    rw [hp]
    rw [mul_pow,show v*(a:ℝ)=(a:ℝ)*v by ring,Real.exp_nat_mul]
    convert hle using 1 <;> ring
  rw [←mul_div_assoc]
  apply (div_le_iff₀ (mul_pos hA hB)).mpr
  rw [tilted_product_coefficient P i j r n hr v]
  calc
    _ = ∑ a ∈ Finset.range (n+1), σ*(realCoeff (iteratedDeriv r (Phi P i)) a*
          realCoeff (iteratedDeriv r (Phi P j)) (n-a)*Real.exp (v*(a:ℝ)))*x^n := by
        rw [Finset.sum_mul,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a _
        ring
    _ ≤ ∑ a ∈ Finset.range (n+1), (C*markedF P j r x)*
          (realCoeff (iteratedDeriv r (Phi P i)) a*(x*Real.exp v)^a) := Finset.sum_le_sum hterm
    _ = (C*markedF P j r x)* ∑ a ∈ Finset.range (n+1),
          realCoeff (iteratedDeriv r (Phi P i)) a*(x*Real.exp v)^a := by rw [Finset.mul_sum]
    _ ≤ (C*markedF P j r x)*markedF P i r (x*Real.exp v) :=
      mul_le_mul_of_nonneg_left hsum (mul_nonneg hC hB.le)
    _ = _ := by ring

lemma tilted_coefficient_transfer (P : PsiTheory) :
    ∃ K M : ℝ, 0 < K ∧ 0 < M ∧ ∀ g n i j r : ℕ,
      17 ≤ g → 2 ≤ n → 1 ≤ i → 1 ≤ j → 1 ≤ r → i+j+r=g+1 →
      complexity i r ≤ complexity j r →
      M ≤ min (complexity g 1:ℝ) ((n-1:ℕ):ℝ) →
      ∀ x ∈ Ioo (0:ℝ) xCritical, (2*(g:ℝ)-1)*Psi x=(n:ℝ)-1 →
      ∀ v : ℝ, x*Real.exp v ∈ Ioo (0:ℝ) xCritical →
      realCoeff (fun z => iteratedDeriv r (Phi P i) ((Real.exp v:ℂ)*z)*
        iteratedDeriv r (Phi P j) z) n /
          realCoeff (iteratedDeriv 1 (Phi P g)) (n-1) ≤
        (K/x)*(markedF P i r (x*Real.exp v)*markedF P j r x/markedF P g 1 x) := by
  obtain ⟨C,hC,hlarge⟩ := untilted_large_component_mass P
  obtain ⟨M,hM,hcenter⟩ := WP.RandomGeometry.marked_saddle_mass_bounds P 1 (by norm_num)
  let c : ℝ := 1/(2*Real.sqrt (2*Real.pi))
  have hc : 0 < c := by dsimp [c];positivity
  refine ⟨C/c,M,div_pos hC hc,hM,?_⟩
  intro g n i j r hg hn hi hj hr he hord hsize x hx hsad v ht
  have hg1 : 1≤g := by omega
  have hh : 0 < (complexity g 1:ℝ) := by exact_mod_cast (show 0 < complexity g 1 by unfold complexity;omega)
  have hv : 0 < euler Psi x := mul_pos hx.1 (Psi_deriv_pos_interior _ ⟨hx.1.le,hx.2⟩)
  let σ : ℝ := Real.sqrt ((complexity g 1:ℝ)*euler Psi x)
  have hσ : 0 < σ := Real.sqrt_pos.mpr (mul_pos hh hv)
  have hFi : 0 < markedF P i r (x*Real.exp v) := marked_real_positive P i r hr _ ht
  have hFj : 0 < markedF P j r x := marked_real_positive P j r hr x hx
  have hFg : 0 < markedF P g 1 x := marked_real_positive P g 1 (by norm_num) x hx
  have hcen : ((n-1:ℕ):ℝ)=(complexity g 1:ℝ)*Psi x := by
    rw [Nat.cast_sub (by omega),Nat.cast_one,
      show complexity g 1=2*g-1 by unfold complexity;omega,
      Nat.cast_sub (by omega),Nat.cast_mul]
    simpa only [Nat.cast_one,Nat.cast_ofNat] using hsad.symm
  have hden := (hcenter g (n-1) x hx hcen hsize).1
  have hD : 0 < cuspMass P g 1 (n-1) x := (mul_pos_iff_of_pos_left hσ).mp (hc.trans_le hden)
  have hB : 0 < realCoeff (iteratedDeriv 1 (Phi P g)) (n-1) := by
    have h : 0 < realCoeff (iteratedDeriv 1 (Phi P g)) (n-1)*x^(n-1) :=
      (div_pos_iff_of_pos_right hFg).mp hD
    exact (mul_pos_iff_of_pos_right (pow_pos hx.1 _)).mp h
  let A : ℝ := realCoeff (fun z => iteratedDeriv r (Phi P i) ((Real.exp v:ℂ)*z)*
    iteratedDeriv r (Phi P j) z) n*x^n/(markedF P i r (x*Real.exp v)*markedF P j r x)
  have hA : 0 ≤ A := by
    dsimp [A]
    apply div_nonneg ?_ (mul_pos hFi hFj).le
    apply mul_nonneg ?_ (pow_nonneg hx.1.le _)
    rw [tilted_product_coefficient P i j r n hr v]
    exact Finset.sum_nonneg (fun a _ => mul_nonneg (mul_nonneg
      ((marked_positiveJets P i r hr).coefficient_nonneg a).1
      ((marked_positiveJets P j r hr).coefficient_nonneg (n-a)).1) (Real.exp_pos _).le)
  have hnum : σ*A≤C := tilted_convolution_mass P i j r n hr x v σ C hx ht hσ hC.le
    (hlarge g i j r hg hi hj hr he hord x hx)
  have hratio := mass_ratio_bound σ c C A (cuspMass P g 1 (n-1) x) hc hA hD hnum hden
  rw [normalized_coefficient_ratio _ _ _ _ x n (n-1) hB.ne' (mul_pos hFi hFj).ne' hFg.ne' hx.1.ne']
  have hp : x^(n-1)/x^n=1/x := by
    have hh : x^n=x^(n-1)*x := by rw [←pow_succ];congr 1;omega
    rw [hh,div_mul_eq_div_div,div_self (pow_ne_zero _ hx.1.ne')]
  rw [hp]
  have h : A/cuspMass P g 1 (n-1) x ≤ C/c := hratio
  have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h
    (one_div_pos.mpr hx.1).le) (div_pos (mul_pos hFi hFj) hFg).le
  convert hm using 1 <;> (try dsimp only [A,cuspMass]) <;> ring

end WP.V5.DenseGeometry.PositiveGenus
