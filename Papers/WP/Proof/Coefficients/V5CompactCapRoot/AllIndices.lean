import Papers.WP.Proof.Coefficients.V5MovingRootBoundary.Uniform
import Papers.WP.Proof.RandomGeometry.PrimitiveCoefficientRatio
import Papers.WP.Proof.Coefficients.V5GraphCoefficient.Normalization
import Papers.WP.Proof.Analysis.DarbouxCoefficient

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
noncomputable section
open scoped BigOperators Topology
namespace WP.V5.Stage1.CompactCapRoot
open Set Filter WP.RandomGeometry WP.V5.Stage1.GraphCoefficient

/-- A TRUE common bound for ALL admissible root extraction indices,
including both forward cases. It is produced from the canonical all-backward
point-mass ratio and the two FIXED forward estimates; no all-index bound,
mean/variance condition or desired result field is a premise. -/
theorem numerical_root_all_indices_bound (P : PsiTheory) (c : ℕ) (hc : c=1 ∨ c=2)
    (a b : ℝ) (ha : 0<a) (hb : b<xCritical) :
    ∃ N : ℕ, ∀ g n : ℕ, N≤g → N≤n → primitiveSaddleX g n∈Icc a b →
      ∀ A : ℕ, A≤n →
      0≤realCoeff (iteratedDeriv c (Phi P g)) (n-A)/
        ((n : ℝ)^(c-1)*primitiveSaddleX g n^((A : ℤ)-(c : ℤ))*
          realCoeff (iteratedDeriv 1 (Phi P g)) (n-1)) ∧
      realCoeff (iteratedDeriv c (Phi P g)) (n-A)/
        ((n : ℝ)^(c-1)*primitiveSaddleX g n^((A : ℤ)-(c : ℤ))*
          realCoeff (iteratedDeriv 1 (Phi P g)) (n-1))≤3 := by
  obtain ⟨H,hH,hback⟩ := primitive_coefficient_ratio P
  obtain ⟨N0,h0⟩ := WP.V5.Stage1.CompactParent.actual_compact_marked_root_uniform P 0 c hc a b ha hb 1 (by norm_num)
  obtain ⟨N1,h1⟩ := WP.V5.Stage1.CompactParent.actual_compact_marked_root_uniform P 1 c hc a b ha hb 1 (by norm_num)
  let N : ℕ := Nat.ceil H+N0+N1+3
  refine ⟨N,?_⟩
  intro g n hg hn hx A hA
  have hg1 : 1≤g := by dsimp only [N] at hg;omega
  have hn2 : 2≤n := by dsimp only [N] at hn;omega
  have hNg0 : N0≤g := by dsimp only [N] at hg;omega
  have hNn0 : N0≤n := by dsimp only [N] at hn;omega
  have hNg1 : N1≤g := by dsimp only [N] at hg;omega
  have hNn1 : N1≤n := by dsimp only [N] at hn;omega
  have hsize : H ≤ min (2*(g : ℝ)-1) ((n-1 : ℕ) : ℝ) := by
    apply le_min
    · have hgceil : Nat.ceil H+1≤g := by dsimp only [N] at hg;omega
      have hgR : (Nat.ceil H : ℝ)+1≤g := by exact_mod_cast hgceil
      have hcR : H≤(Nat.ceil H : ℝ) := Nat.le_ceil _
      linarith
    · apply (Nat.le_ceil H).trans
      exact_mod_cast (show Nat.ceil H≤n-1 by dsimp only [N] at hn;omega)
  obtain ⟨hxi,hparent,hcoef⟩ := hback g n hg1 hsize
  have hxpos : 0<primitiveSaddleX g n := hxi.1
  have hnr : (0 : ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hc1 : 1≤c := by omega
  have hpositive := marked_coefficient_pos P g c (n-A) hc1 (by unfold Stable;omega)
  refine ⟨div_nonneg hpositive.le (by positivity),?_⟩
  by_cases hA0 : A=0
  · subst A
    have hh := (abs_le.mp (h0 g n hNg0 hNn0 hx)).2
    linarith
  by_cases hA1 : A=1
  · subst A
    have hh := (abs_le.mp (h1 g n hNg1 hNn1 hx)).2
    linarith
  have hA2 : 2≤A := by omega
  rcases hc with rfl|rfl
  · have hu : A-1≤n-1 := by omega
    have hi : n-1-(A-1)=n-A := by omega
    have hbnd := hcoef (A-1) hu
    rw [hi] at hbnd
    have hz : (A : ℤ)-1=((A-1 : ℕ) : ℤ) := by omega
    simp only [Nat.sub_self,pow_zero,one_mul,Nat.cast_one,hz,zpow_natCast]
    apply (div_le_iff₀ (mul_pos (pow_pos hxi.1 _) hparent)).mpr
    simpa only [mul_assoc] using (div_le_iff₀ hparent).mp hbnd
  · have hu : A-2≤n-1 := by omega
    have hi : n-1-(A-2)=n-A+1 := by omega
    have hbnd := hcoef (A-2) hu
    rw [hi] at hbnd
    have hz : (A : ℤ)-2=((A-2 : ℕ) : ℤ) := by omega
    have hshift : realCoeff (iteratedDeriv 1 (Phi P g)) (n-A+1)/
        (primitiveSaddleX g n^(A-2)*realCoeff (iteratedDeriv 1 (Phi P g)) (n-1))≤3 := by
      apply (div_le_iff₀ (mul_pos (pow_pos hxi.1 _) hparent)).mpr
      simpa only [mul_assoc] using (div_le_iff₀ hparent).mp hbnd
    have hshift0 : 0≤realCoeff (iteratedDeriv 1 (Phi P g)) (n-A+1)/
        (primitiveSaddleX g n^(A-2)*realCoeff (iteratedDeriv 1 (Phi P g)) (n-1)) := by
      exact div_nonneg (marked_coefficient_pos P g 1 (n-A+1) (by omega) (by unfold Stable;omega)).le (by positivity)
    have hfac : 0≤(((n-A : ℕ) : ℝ)+1)/(n : ℝ) ∧ (((n-A : ℕ) : ℝ)+1)/(n : ℝ)≤1 := by
      refine ⟨by positivity,(div_le_iff₀ hnr).mpr ?_⟩
      rw [one_mul]
      exact_mod_cast (show n-A+1≤n by omega)
    have hderiv : realCoeff (iteratedDeriv 2 (Phi P g)) (n-A)=
        (((n-A : ℕ) : ℝ)+1)*realCoeff (iteratedDeriv 1 (Phi P g)) (n-A+1) := by
      simpa only [show 2=1+1 from rfl,iteratedDeriv_succ] using
        WP.Analysis.realCoeff_derivative_exact (iteratedDeriv 1 (Phi P g)) (n-A)
    simp only [Nat.reduceSub,pow_one,Nat.cast_ofNat,hz,zpow_natCast]
    rw [hderiv]
    calc
      _ = ((((n-A : ℕ) : ℝ)+1)/(n : ℝ))*(realCoeff (iteratedDeriv 1 (Phi P g)) (n-A+1)/
          (primitiveSaddleX g n^(A-2)*realCoeff (iteratedDeriv 1 (Phi P g)) (n-1))) := by ring
      _ ≤ 1*3 := mul_le_mul hfac.2 hshift hshift0 (by norm_num)
      _ = 3 := by ring

end WP.V5.Stage1.CompactCapRoot
