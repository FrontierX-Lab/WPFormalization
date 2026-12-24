import Papers.WP.Proof.Coefficients.V5BoundedDenseCapRoot.UniformLimit

set_option autoImplicit false
noncomputable section
universe u v
namespace WP.V5.Stage1.BoundedCapRoot
open Set Filter WP.RandomGeometry WP.V5.DenseGeometry WP.V5.DenseShifts WP.External
open WP.V5.Stage1.ActualBoundaryGraph
open scoped Topology BigOperators

/-- The literal source coefficient error, without absorbing any boundary
factor into the normalizing parent coefficient. -/
def sourceCapRootError (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (b : ℕ) (p : Fin b → ℕ) (L : ∀ i, Fin (p i) → ℝ)
    (g n a0 c : ℕ) (R : Fin c → ℝ) : ℝ :=
  PowerSeries.coeff (n-a0) (boundedCapRootSeries P G b p L g c R) /
    ((n : ℝ)^(c-1)*primitiveSaddleX g n ^ ((a0 : ℤ)-(c : ℤ))*
      realCoeff (iteratedDeriv 1 (Phi P g)) (n-1)) -
    criticalBoundaryProduct R*capProductValue P G b p L xCritical

theorem source_error_identity (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (b : ℕ) (p : Fin b → ℕ) (L : ∀ i, Fin (p i) → ℝ)
    (g n a0 c : ℕ) (R : Fin c → ℝ) :
    sourceCapRootError P G b p L g n a0 c R =
      criticalBoundaryProduct R*boundedCapRootError P G b p L g n a0 c R := by
  have hB : criticalBoundaryProduct R ≠ 0 :=
    (zero_lt_one.trans_le (one_le_boundaryFactor_product y₀ R)).ne'
  unfold sourceCapRootError boundedCapRootError
  field_simp [hB]

/-- Full same-G actual bounded root/cap coefficient factorization at the
critical endpoint, uniformly on the complete joint boundary box. All
source n and signed x powers and original critical profile factors remain literal. -/
theorem source_cap_root_uniform_box (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (b : ℕ) (p : Fin b → ℕ) (hp : ∀ i, 1 ≤ p i) (hp2 : ∀ i, p i ≤ 2)
    (L0 : ℝ) (hL0 : 0 ≤ L0) (n : ℕ → ℕ) (hn : DenseGrowth n)
    (a0 c : ℕ) (hc : c=1 ∨ c=2) (η : ℝ) (hη : 0 < η) :
    ∀ᶠ g in atTop, ∀ L : ∀ i, Fin (p i) → ℝ,
      (∀ i t, L i t ∈ Icc (0 : ℝ) L0) → ∀ R : Fin c → ℝ,
      (∀ i, R i ∈ Icc (0 : ℝ) L0) → |sourceCapRootError P G b p L g (n g) a0 c R| ≤ η := by
  obtain ⟨B,hB,hprofile⟩ := boundaryFactor_product_uniform_compact_bound c L0
  have hBp : 0 < B := zero_lt_one.trans_le hB
  filter_upwards [bounded_cap_root_uniform_box P G b p hp hp2 L0 hL0 n hn a0 c hc
      (η/B) (div_pos hη hBp)] with g hg
  intro L hL R hR
  have hcrit : 0 < criticalBoundaryProduct R :=
    zero_lt_one.trans_le (one_le_boundaryFactor_product y₀ R)
  have hcritB : criticalBoundaryProduct R ≤ B := hprofile y₀ ⟨y₀_pos.le,le_refl _⟩ R hR
  rw [source_error_identity,abs_mul,abs_of_pos hcrit]
  calc
    _ ≤ B*(η/B) := mul_le_mul hcritB (hg L hL R hR) (abs_nonneg _) hBp.le
    _ = η := by field_simp

theorem source_cap_root_varying_box (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (b : ℕ) (p : Fin b → ℕ) (hp : ∀ i, 1 ≤ p i) (hp2 : ∀ i, p i ≤ 2)
    (L0 : ℝ) (hL0 : 0 ≤ L0) (Ls : ℕ → ∀ i, Fin (p i) → ℝ)
    (hLs : ∀ g i t, Ls g i t ∈ Icc (0 : ℝ) L0)
    (n : ℕ → ℕ) (hn : DenseGrowth n) (a0 c : ℕ) (hc : c=1 ∨ c=2)
    (Rs : ℕ → Fin c → ℝ) (hRs : ∀ g i, Rs g i ∈ Icc (0 : ℝ) L0) :
    Tendsto (fun g => sourceCapRootError P G b p (Ls g) g (n g) a0 c (Rs g)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro η hη
  filter_upwards [source_cap_root_uniform_box P G b p hp hp2 L0 hL0 n hn a0 c hc
      (η/2) (half_pos hη)] with g hg
  have hh := hg (Ls g) (hLs g) (Rs g) (hRs g)
  simpa only [Real.dist_eq,sub_zero] using hh.trans_lt (half_lt_self hη)

end WP.V5.Stage1.BoundedCapRoot
