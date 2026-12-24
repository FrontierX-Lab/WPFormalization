import Papers.WP.Proof.Spectral.Huang.MeanSource.ActualCorrection.Quadratic
import Papers.WP.Proof.Spectral.Huang.Bump.HuangBumpTests

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency.types false
universe u v w
namespace WP.V5.Spectral.ActualResponse
open WP.External CriticalCountProof CriticalMeanProof Real Polynomial
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource

private lemma abs_sub_bound (a b:ℝ) : |a-b|≤|a|+|b| := by
  simpa only [sub_eq_add_neg,abs_neg] using abs_add_le a (-b)

lemma quadratic_abs_bound (n:ℕ) (a0 a1 a2 A0 A1 A2:ℝ)
    (h0:|a0|≤A0) (h1:|a1|≤A1) (h2:|a2|≤A2) :
    |a0+(n:ℝ)*a1+(Nat.choose n 2:ℝ)*a2|≤(A0+A1+A2)*(n+1:ℝ)^2 := by
  have hA0 : 0≤A0 := (abs_nonneg _).trans h0
  have hA1 : 0≤A1 := (abs_nonneg _).trans h1
  have hA2 : 0≤A2 := (abs_nonneg _).trans h2
  have hn : 0≤(n:ℝ) := Nat.cast_nonneg _
  have hc : 0≤(Nat.choose n 2:ℝ) := Nat.cast_nonneg _
  have hc' : (Nat.choose n 2:ℝ)≤(n+1:ℝ)^2 := by
    rw [Nat.cast_choose_two]
    nlinarith
  have hn' : (n:ℝ)≤(n+1:ℝ)^2 := by nlinarith
  have ho : (1:ℝ)≤(n+1:ℝ)^2 := by nlinarith
  calc
    _ ≤ |a0+(n:ℝ)*a1|+|(Nat.choose n 2:ℝ)*a2| := abs_add_le _ _
    _ ≤ |a0|+|(n:ℝ)*a1|+|(Nat.choose n 2:ℝ)*a2| := by gcongr;exact abs_add_le _ _
    _ = |a0|+(n:ℝ)*|a1|+(Nat.choose n 2:ℝ)*|a2| := by rw [abs_mul,abs_of_nonneg hn,abs_mul,abs_of_nonneg hc]
    _ ≤ A0+(n:ℝ)*A1+(Nat.choose n 2:ℝ)*A2 := by gcongr
    _ ≤ A0*(n+1:ℝ)^2+A1*(n+1:ℝ)^2+A2*(n+1:ℝ)^2 := by
      exact add_le_add (add_le_add (by nlinarith) (by nlinarith)) (by nlinarith)
    _ = _ := by ring

/-- The actual interpolation coefficients are bounded by the three fixed
actual values. No globally chosen old coefficient family is used. -/
theorem actual_first_correction_bound_of_three {P:WP.PsiTheory}
    (G:WeilPeterssonGeometry.{u,v} P) (H:HyperbolicCurveGeometry.{u,v,w} G)
    (A:HuangCarrierGeometry G H)
    (B:SourceBundle A.ambient A.complete_domain) (W:ClassicalWPSource B)
    (D:ClassicalBorderedWPSource W A.bordered) (n:ℕ) (f:HuangTestSpace)
    (C1 C2 C3:ℝ)
    (h1:|firstCorrection G H A 1 f|≤C1)
    (h2:|firstCorrection G H A 2 f|≤C2)
    (h3:|firstCorrection G H A 3 f|≤C3) :
    |firstCorrection G H A n f|≤(6*C1+8*C2+3*C3)*(n+1:ℝ)^2 ∧
      |correctionW2 G H A f|≤C1+2*C2+C3 := by
  have h0 : |correctionW0 G H A f|≤3*C1+3*C2+C3 := by
    unfold correctionW0
    calc
      _ ≤ |3*firstCorrection G H A 1 f-3*firstCorrection G H A 2 f|+|firstCorrection G H A 3 f| := abs_add_le _ _
      _ ≤ |3*firstCorrection G H A 1 f|+|3*firstCorrection G H A 2 f|+|firstCorrection G H A 3 f| := by gcongr;exact abs_sub_bound _ _
      _ ≤ _ := by norm_num [abs_mul];nlinarith
  have hw1 : |correctionW1 G H A f|≤2*C1+3*C2+C3 := by
    unfold correctionW1
    calc
      _ ≤ |3*firstCorrection G H A 2 f-2*firstCorrection G H A 1 f|+|firstCorrection G H A 3 f| := abs_sub_bound _ _
      _ ≤ |3*firstCorrection G H A 2 f|+|2*firstCorrection G H A 1 f|+|firstCorrection G H A 3 f| := by gcongr;exact abs_sub_bound _ _
      _ ≤ _ := by norm_num [abs_mul];nlinarith
  have hw2 : |correctionW2 G H A f|≤C1+2*C2+C3 := by
    unfold correctionW2
    calc
      _ ≤ |firstCorrection G H A 3 f-2*firstCorrection G H A 2 f|+|firstCorrection G H A 1 f| := abs_add_le _ _
      _ ≤ |firstCorrection G H A 3 f|+|2*firstCorrection G H A 2 f|+|firstCorrection G H A 1 f| := by gcongr;exact abs_sub_bound _ _
      _ ≤ _ := by norm_num [abs_mul];nlinarith
  refine ⟨?_,hw2⟩
  rw [ActualMeanCorrection.actual_source_first_correction_quadratic G H A B W D n f]
  exact (quadratic_abs_bound n _ _ _ _ _ _ h0 hw1 hw2).trans_eq (by ring)

end WP.V5.Spectral.ActualResponse
