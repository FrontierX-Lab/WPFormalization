import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointSeedDVV

/-! The three independent genus-two tests are integrals on the marked atlas. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Descendant

open WP.AlgebraicGeometry.MarkedCurves.Clutch


def genusTwoIntegral {n : ℕ} (d : Fin n → ℕ) : ℝ := by
  let h : WP.Stable 2 n := by unfold WP.Stable; omega
  exact actualIntegral h (@markedProduct n (Carrier h) (ring h) (marked h) d)

def SeedIntegrals : Prop :=
  genusTwoIntegral ![4] = 1/1152 ∧ genusTwoIntegral ![2,3] = 29/5760 ∧
    genusTwoIntegral ![2,2,2] = 7/240

theorem integral_read {n : ℕ} (d : Fin n → ℕ) :
    genusTwoIntegral d = geometricPsi 2 ((List.ofFn d).map Int.ofNat) :=
  geometricPsi_integral _ _

theorem seed_values :
    SeedIntegrals ↔ geometricPsi 2 [4] = 1/1152 ∧ geometricPsi 2 [2,3] = 29/5760 ∧
      geometricPsi 2 [2,2,2] = 7/240 := by
  rw [SeedIntegrals, integral_read, integral_read, integral_read]
  simp [List.ofFn_succ]

def GenusTwoDVV : Prop :=
  ∀ (pivot : ℕ) (d : List ℤ), (∀ k ∈ d, 0 ≤ k) →
    2 ≤ WP.complexity 2 (d.length+1) →
    WP.weighted geometricPsi 2 ((pivot : ℤ) :: d) = WP.dvvRHS geometricPsi 2 pivot d

theorem integrals_of_dvv (H : GenusTwoDVV) : SeedIntegrals := by
  have h₁ := H 4 [] (by simp) (by decide)
  have h₂ := H 2 [3] (by norm_num) (by decide)
  have h₃ := H 2 [2,2] (by norm_num) (by decide)
  rw [dvv_four] at h₁
  rw [dvv_pair] at h₂
  rw [dvv_triple] at h₃
  norm_num [WP.weighted, WP.doubleWeight, WP.oddFactorial] at h₁ h₂ h₃
  rw [seed_values]
  exact ⟨by linarith, by linarith, by linarith⟩

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Descendant
