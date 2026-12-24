import Papers.WP.Proof.RandomGeometry.V5Dense.SignedParentShift.RootCoefficients
import Papers.WP.Proof.Coefficients.V5GraphCoefficient.PointMass
import Papers.WP.Proof.Coefficients.V5GraphCoefficient.Normalization

set_option autoImplicit false
noncomputable section
namespace WP.V5.Stage1.CapRoot
open Set Filter WP.RandomGeometry WP.V5.DenseGeometry WP.V5.DenseShifts
open WP.V5.Stage1.GraphCoefficient WP.V5.Stage1.SignedParentShift
open scoped Topology BigOperators

/-- The actual root coefficient-law mass relative to its model center. -/
def parentMassRatio (P : PsiTheory) (g n j : ℕ) : ℝ :=
  (realCoeff (iteratedDeriv 1 (Phi P g)) j * primitiveSaddleX g n ^ j) /
    (realCoeff (iteratedDeriv 1 (Phi P g)) (n-1) * primitiveSaddleX g n ^ (n-1))

theorem parent_mass_nonneg (P : PsiTheory) (g n j : ℕ)
    (hg : 1 ≤ g) (hn : 2 ≤ n) : 0 ≤ parentMassRatio P g n j := by
  have hx := (general_planar_saddle_mem g n hg hn).1
  exact div_nonneg (mul_nonneg ((marked_positiveJets P g 1 (by norm_num)).coefficient_nonneg j).1
    (pow_nonneg hx.le _))
    (mul_nonneg (parent_coefficient_pos P g n hg (by omega)).le (pow_nonneg hx.le _))

/-- The existing global point-mass upper bound and actual parent saddle
lower bound give one constant for ALL coefficient indices. -/
theorem parent_mass_uniform_bound (P : PsiTheory) :
    ∃ K : ℝ, 0 < K ∧ ∃ N : ℕ, ∀ g n : ℕ, N ≤ g → N ≤ n →
      ∀ j : ℕ, 0 ≤ parentMassRatio P g n j ∧ parentMassRatio P g n j ≤ K := by
  obtain ⟨C,hC,hup⟩ := actual_product_point_mass P
  obtain ⟨M,hM,hlo⟩ := marked_saddle_mass_bounds P 1 (by norm_num)
  let c : ℝ := 1/(2*Real.sqrt (2*Real.pi))
  have hc : 0 < c := by dsimp [c]; positivity
  let N : ℕ := Nat.ceil M+18
  refine ⟨C/c,div_pos hC hc,N,?_⟩
  intro g n hg hn j
  have hgi : 1 ≤ g := by dsimp [N] at hg; omega
  have hni : 2 ≤ n := by dsimp [N] at hn; omega
  have hx := general_planar_saddle_mem g n hgi hni
  let x := primitiveSaddleX g n
  let F := markedF P g 1 x
  let σ := standardDeviation g n
  have hF : 0 < F := marked_real_positive P g 1 (by norm_num) x hx
  have hσ : 0 < σ := standardDeviation_pos g n hgi hni
  have hcoef := parent_coefficient_pos P g n hgi (by omega)
  have hsize : M ≤ min (complexity g 1 : ℝ) ((n-1 : ℕ) : ℝ) := by
    apply le_min
    · apply (Nat.le_ceil M).trans
      exact_mod_cast (show Nat.ceil M ≤ complexity g 1 by dsimp [N] at hg; unfold complexity; omega)
    · apply (Nat.le_ceil M).trans
      exact_mod_cast (show Nat.ceil M ≤ n-1 by dsimp [N] at hn; omega)
  have hcenter := exact_saddle_center g n hgi hni
  have hden := (hlo g (n-1) x hx hcenter hsize).1
  have hnum := hup 1 g 0 (fun _ => 1) (fun _ => g)
    (fun _ => le_refl 1) (by simp) (by dsimp [N] at hg; omega) x hx j
  have he : exteriorProduct P (fun _ : Fin 1 => 1) (fun _ => g) =
      iteratedDeriv 1 (Phi P g) := by
    funext z
    simp only [exteriorProduct,Fin.prod_univ_one]
  rw [he] at hnum
  change realCoeff (iteratedDeriv 1 (Phi P g)) j*x^j/F ≤ C/σ at hnum
  have hnum' : σ*(realCoeff (iteratedDeriv 1 (Phi P g)) j*x^j/F) ≤ C := by
    simpa only [mul_comm] using (le_div_iff₀ hσ).mp hnum
  have hA : 0 ≤ realCoeff (iteratedDeriv 1 (Phi P g)) j*x^j/F :=
    div_nonneg (mul_nonneg ((marked_positiveJets P g 1 (by norm_num)).coefficient_nonneg j).1
      (pow_nonneg hx.1.le _)) hF.le
  have hB : 0 < cuspMass P g 1 (n-1) x :=
    div_pos (mul_pos hcoef (pow_pos hx.1 _)) hF
  have hr := mass_ratio_bound σ c C _ _ hc hA hB hnum' hden
  refine ⟨parent_mass_nonneg P g n j hgi hni,?_⟩
  have hid : (realCoeff (iteratedDeriv 1 (Phi P g)) j*x^j/F) /
      cuspMass P g 1 (n-1) x = parentMassRatio P g n j := by
    unfold cuspMass parentMassRatio
    field_simp [hF.ne']
    dsimp only [F,x]
    ring
  rw [hid] at hr
  exact hr

end WP.V5.Stage1.CapRoot
