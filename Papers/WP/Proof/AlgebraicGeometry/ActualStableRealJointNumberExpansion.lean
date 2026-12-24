import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNumberVolume
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutAbsoluteTransfer

/-! The original estimates for the actual moduli measure at all positive marking counts. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Cutting.Numerical

open WP.HigherOrder WP.V5.GenuineChildCut

theorem marked_expansion (P : WP.PsiTheory) :
    ∃ C B c : ℝ, 0 < C ∧ 0 < B ∧ 0 < c ∧ ∃ g₀ : ℕ, 2 ≤ g₀ ∧
      (∀ g K : ℕ, g₀ ≤ g → (K : ℝ) ≤ c*(2*(g : ℝ)-1) → ∀ n : ℕ, 0 < n →
        |measuredCusp g n/leadingVolume g n -
          ∑ j ∈ Finset.range (K+1), absoluteCoefficient P j g n/(2*(g : ℝ)-1)^j| ≤
            C*B^(K+1)*((K+1).factorial : ℝ)/(2*(g : ℝ)-1)^(K+1)) ∧
      (∀ g : ℕ, g₀ ≤ g → ∀ j n : ℕ,
        |absoluteCoefficient P j g n| ≤ C*B^j*(j.factorial : ℝ)) ∧
      (∃ C' : ℝ, 0 < C' ∧ ∀ g : ℕ, g₀ ≤ g → ∀ n : ℕ, 0 < n →
        |measuredCusp g n/leadingVolume g n-1| ≤ C'/(g : ℝ)) ∧
      (∃ c' a C' : ℝ, 0 < c' ∧ c' ≤ c ∧ 0 < a ∧ 0 < C' ∧
        ∀ g : ℕ, g₀ ≤ g → ∀ n : ℕ, 0 < n →
          |measuredCusp g n/leadingVolume g n -
            ∑ j ∈ Finset.range (⌊c'*(2*(g : ℝ)-1)⌋₊+1),
              absoluteCoefficient P j g n/(2*(g : ℝ)-1)^j| ≤
                C'*Real.exp (-a*(g : ℝ))) := by
  apply volume_expansion P measuredCusp (fun n => 0 < n)
  intro g n hg hn
  exact cusp P hn (by unfold WP.Stable; omega)

def ClosedMass (P : WP.PsiTheory) : Prop :=
  ∀ g : ℕ, 2 ≤ g → measuredCusp g 0 = WP.volumeModel P g 0

theorem cusp_iff (P : WP.PsiTheory) :
    (∀ g n : ℕ, WP.Stable g n → measuredCusp g n = WP.volumeModel P g n) ↔ ClosedMass P := by
  refine ⟨fun h g hg => h g 0 (by unfold WP.Stable; omega),?_⟩
  intro h g n hs
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · exact h g (by unfold WP.Stable at hs; omega)
  exact cusp P hn hs

theorem total_expansion (P : WP.PsiTheory) (h : ClosedMass P) :
    ∃ C B c : ℝ, 0 < C ∧ 0 < B ∧ 0 < c ∧ ∃ g₀ : ℕ, 2 ≤ g₀ ∧
      (∀ g K : ℕ, g₀ ≤ g → (K : ℝ) ≤ c*(2*(g : ℝ)-1) → ∀ n : ℕ,
        |measuredCusp g n/leadingVolume g n -
          ∑ j ∈ Finset.range (K+1), absoluteCoefficient P j g n/(2*(g : ℝ)-1)^j| ≤
            C*B^(K+1)*((K+1).factorial : ℝ)/(2*(g : ℝ)-1)^(K+1)) ∧
      (∀ g : ℕ, g₀ ≤ g → ∀ j n : ℕ,
        |absoluteCoefficient P j g n| ≤ C*B^j*(j.factorial : ℝ)) ∧
      (∃ C' : ℝ, 0 < C' ∧ ∀ g : ℕ, g₀ ≤ g → ∀ n : ℕ,
        |measuredCusp g n/leadingVolume g n-1| ≤ C'/(g : ℝ)) ∧
      (∃ c' a C' : ℝ, 0 < c' ∧ c' ≤ c ∧ 0 < a ∧ 0 < C' ∧
        ∀ g : ℕ, g₀ ≤ g → ∀ n : ℕ,
          |measuredCusp g n/leadingVolume g n -
            ∑ j ∈ Finset.range (⌊c'*(2*(g : ℝ)-1)⌋₊+1),
              absoluteCoefficient P j g n/(2*(g : ℝ)-1)^j| ≤
                C'*Real.exp (-a*(g : ℝ))) := by
  have H := volume_expansion P measuredCusp (fun _ => True)
    (fun g n hg _ => (cusp_iff P).mpr h g n (by unfold WP.Stable; omega))
  simpa only [true_implies] using H

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Cutting.Numerical
