import Papers.WP.Proof.Coefficients.V5BoundedDenseCapRoot.BoundaryRatio

set_option autoImplicit false
noncomputable section
universe u v
namespace WP.V5.Stage1.BoundedCapRoot
open Set Filter WP.RandomGeometry WP.V5.DenseGeometry WP.V5.DenseShifts WP.External
open WP.V5.Stage1.BoundaryGraph WP.V5.Stage1.GraphCoefficient WP.V5.Stage1.CapRoot
open scoped Topology BigOperators

theorem boundary_root_ratio_box_bound (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (c : ℕ) (hc : 1 ≤ c) (L0 : ℝ) :
    ∃ B : ℝ, 0 < B ∧ ∀ g : ℕ, 1 ≤ g → ∀ L : Fin c → ℝ,
      (∀ i, L i ∈ Icc (0 : ℝ) L0) → ∀ j : ℕ,
        0 ≤ boundaryRootRatio P G g c L j ∧ boundaryRootRatio P G g c L j ≤ B := by
  let B := Real.exp ((c : ℝ)*L0/2)
  have hB : 0 < B := Real.exp_pos _
  refine ⟨B,hB,?_⟩
  intro g hg L hL j
  have hcoef := marked_coefficient_pos P g c j hc (by unfold Stable; omega)
  have hcb := boundary_coefficient_sandwich P G g c hc L (fun i => (hL i).1) j
  have hcrit : 1 ≤ criticalBoundaryProduct L := one_le_boundaryFactor_product y₀ L
  have hcritpos : 0 < criticalBoundaryProduct L := zero_lt_one.trans_le hcrit
  have hsum : (∑ i, L i) ≤ (c : ℝ)*L0 := by
    calc
      _ ≤ ∑ _i : Fin c, L0 := Finset.sum_le_sum (fun i _ => (hL i).2)
      _ = _ := by simp
  have hbudget : boundaryBudget L ≤ B := Real.exp_le_exp.mpr (by linarith)
  unfold boundaryRootRatio
  refine ⟨div_nonneg hcb.1 (mul_nonneg hcoef.le hcritpos.le),
    (div_le_iff₀ (mul_pos hcoef hcritpos)).mpr ?_⟩
  calc
    _ ≤ boundaryBudget L*realCoeff (iteratedDeriv c (Phi P g)) j := hcb.2.2
    _ ≤ B*realCoeff (iteratedDeriv c (Phi P g)) j := mul_le_mul_of_nonneg_right hbudget hcoef.le
    _ ≤ _ := by nlinarith [mul_nonneg (mul_pos hB hcoef).le (sub_nonneg.mpr hcrit)]

def boundedRootTerm (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (g n a0 c : ℕ) (L : Fin c → ℝ) (j : ℕ) : ℝ :=
  if j ≤ n-a0 then boundaryCoefficient P G g c L (n-a0-j) /
    ((n : ℝ)^(c-1)*primitiveSaddleX g n ^ ((a0 : ℤ)+(j : ℤ)-(c : ℤ))*
      realCoeff (iteratedDeriv 1 (Phi P g)) (n-1)*criticalBoundaryProduct L)
  else 0

theorem bounded_root_term_factor (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (g n a0 c : ℕ) (hc : 1 ≤ c) (hg : 1 ≤ g) (L : Fin c → ℝ) (j : ℕ) :
    boundedRootTerm P G g n a0 c L j =
      boundaryRootRatio P G g c L (n-a0-j)*rootCoefficientTerm P g n a0 c j := by
  by_cases hj : j ≤ n-a0
  · have hcoef := marked_coefficient_pos P g c (n-a0-j) hc (by unfold Stable; omega)
    simp only [boundedRootTerm,rootCoefficientTerm,hj,ite_true,boundaryRootRatio]
    field_simp [hcoef.ne']
  · simp only [boundedRootTerm,rootCoefficientTerm,hj,ite_false,mul_zero]

theorem bounded_root_term_tendsto_one (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (n : ℕ → ℕ) (hn : DenseGrowth n) (a0 c j : ℕ) (hc : c=1 ∨ c=2)
    (L0 : ℝ) (hL0 : 0 ≤ L0) (Ls : ℕ → Fin c → ℝ)
    (hLs : ∀ g i, Ls g i ∈ Icc (0 : ℝ) L0) :
    Tendsto (fun g => boundedRootTerm P G g (n g) a0 c (Ls g) j) atTop (𝓝 1) := by
  have hc1 : 1 ≤ c := by omega
  have hboundary := boundary_root_ratio_tendsto_one P G n hn (a0+j) c hc1 L0 hL0 Ls hLs
  have hprod := hboundary.mul (root_term_tendsto_one P n hn a0 c j hc)
  simp only [one_mul] at hprod
  apply hprod.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with g hg
  rw [bounded_root_term_factor P G g (n g) a0 c hc1 hg (Ls g) j,Nat.sub_sub]

theorem bounded_root_term_uniform_bound (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (n : ℕ → ℕ) (hn : DenseGrowth n) (a0 c : ℕ) (hc : c=1 ∨ c=2)
    (L0 : ℝ) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ g in atTop, ∀ L : Fin c → ℝ,
      (∀ i, L i ∈ Icc (0 : ℝ) L0) → ∀ j : ℕ,
        0 ≤ boundedRootTerm P G g (n g) a0 c L j ∧ boundedRootTerm P G g (n g) a0 c L j ≤ D := by
  obtain ⟨B,hB,hboundary⟩ := boundary_root_ratio_box_bound P G c (by omega) L0
  obtain ⟨K,hK,hroot⟩ := root_term_uniform_bound P n hn a0 c hc
  refine ⟨B*K,mul_pos hB hK,?_⟩
  filter_upwards [hroot,eventually_ge_atTop (1 : ℕ)] with g hrg hg
  intro L hL j
  rw [bounded_root_term_factor P G g (n g) a0 c (by omega) hg L j]
  have hb := hboundary g hg L hL (n g-a0-j)
  have hr := hrg j
  exact ⟨mul_nonneg hb.1 hr.1,mul_le_mul hb.2 hr.2 hr.1 hB.le⟩

end WP.V5.Stage1.BoundedCapRoot
