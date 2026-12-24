import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNumberPhysicalTest
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGeometricIntersection

/-! Eventual sample equality suffices for the asymptotic estimates. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.External MeasureTheory WP.V5.GenuineChildCut WP.Analysis.DifferentialPolynomials
open Leading

namespace Cutting.Numerical

open WP.HigherOrder

def SampleTail (m : ℕ) : Prop :=
  ∀ g : ℕ, m ≤ g → 2 ≤ g →
    ClosedFibre.pointedTotal g = (2 * (g : ℝ) - 2) * ClosedFibre.closedTotal g

theorem sample_expansion (P : WP.PsiTheory) {m : ℕ} (h : SampleTail m) :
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
  let V := fun g n => if m ≤ g then measuredCusp g n else WP.volumeModel P g n
  have hV : ∀ g n : ℕ, 2 ≤ g → True → V g n = WP.volumeModel P g n := by
    intro g n hg _
    dsimp only [V]
    split
    · rename_i hm
      rcases Nat.eq_zero_or_pos n with rfl|hn
      · have hc := (closed_iff P (g := g) (by unfold WP.Stable; omega)).mpr (h g hm hg)
        rw [show (0 : Fin 0 → ℝ) = (fun _ => 0) by rfl,
          WP.Geometry.boundaryVolumeModel_zero] at hc
        exact hc
      exact cusp P hn (by unfold WP.Stable; omega)
    · rfl
  obtain ⟨C,B,c,hC,hB,hc,g₀,hg₀,hk,hj,⟨D,hD,hd⟩,⟨b,a,H,hb,hbc,ha,hH,he⟩⟩ :=
    volume_expansion P V (fun _ => True) hV
  refine ⟨C,B,c,hC,hB,hc,max g₀ m,by omega,?_,?_,⟨D,hD,?_⟩,⟨b,a,H,hb,hbc,ha,hH,?_⟩⟩
  · intro g K hg hK n
    simpa only [V, ite_eq_left (le_of_max_le_right hg)] using hk g K (by omega) hK n trivial
  · exact fun g hg => hj g (by omega)
  · intro g hg n
    simpa only [V, ite_eq_left (le_of_max_le_right hg)] using hd g (by omega) n trivial
  · intro g hg n
    simpa only [V, ite_eq_left (le_of_max_le_right hg)] using he g (by omega) n trivial

end Cutting.Numerical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
