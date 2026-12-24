import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointSeedAgreement

/-! Exact genus-two criteria for the original geometric DVV and boundary equations. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Descendant

open WP.AlgebraicGeometry.MarkedCurves.Clutch


open WP.Analysis.DifferentialPolynomials
local notation "T" => topologicalPsiTheory

theorem rhs_two (H : SeedIntegrals) (p : ℕ) (d : List ℤ) :
    WP.dvvRHS geometricPsi 2 p d = WP.dvvRHS (T).psi 2 p d := by
  rw [WP.dvvRHS, WP.dvvRHS]
  simp only [agree_through_two H (le_refl 2),
    agree_through_two H (show 2-1 ≤ 2 by decide)]
  congr 2
  refine Finset.sum_congr rfl fun u _ => ?_
  refine Finset.sum_congr rfl fun g hg => ?_
  refine Finset.sum_congr rfl fun I _ => ?_
  have he : g ≤ 2 := Finset.mem_range_succ_iff.mp hg
  rw [agree_through_two H he, agree_through_two H (Nat.sub_le 2 g)]

theorem dvv_iff_integrals : GenusTwoDVV ↔ SeedIntegrals := by
  refine ⟨integrals_of_dvv, fun H p d h₁ h₂ => ?_⟩
  rw [agree_through_two H (le_refl 2), rhs_two H]
  exact (T).dvv 2 p d h₁ h₂

def GenusTwoBoundary : Prop :=
  ∀ (m : ℤ) (d : List ℤ), 2 ≤ m → (∀ i ∈ d, 2 ≤ i ∧ i ≤ m) →
    (m :: d).sum = 3 * (2 : ℤ) - 3 + (m :: d).length →
    let L := (m+1) :: d
    (2 * (2 : ℝ) + L.length - 1) * geometricPsi 2 (0 :: L) = boundary geometricPsi 2 L

theorem cotangent_formula (L : List ℤ) (hL : ∀ i ∈ L, 0 ≤ i) :
    Loop.cotangentTest 2 L (by decide) =
      (2 * (2 : ℝ) + L.length - 1) * geometricPsi 2 (0 :: L) := by
  rw [Loop.cotangentTest_eq 2 L _ hL, geometricPsi_dilaton 2 _
    (by unfold WP.Stable; omega), List.length_cons, Nat.cast_add, Nat.cast_one]
  ring

theorem boundary_iff_integrals : GenusTwoBoundary ↔ SeedIntegrals := by
  constructor
  · intro H
    rw [← clutch_iff_integrals, cotangent_formula _ (by norm_num),
      cotangent_formula _ (by norm_num), cotangent_formula _ (by norm_num)]
    exact ⟨H 4 [] (by decide) (by simp) (by decide),
      H 3 [2] (by decide) (by norm_num) (by decide),
      H 2 [2,2] (by decide) (by norm_num) (by decide)⟩
  intro H m d hm hd _
  dsimp only
  rw [agree_two H]
  apply numerical_tests
  intro i hi
  rcases List.mem_cons.mp hi with h|h
  · omega
  exact (hd i h).1

theorem boundary_iff_dvv : GenusTwoBoundary ↔ GenusTwoDVV :=
  boundary_iff_integrals.trans dvv_iff_integrals.symm

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Descendant
