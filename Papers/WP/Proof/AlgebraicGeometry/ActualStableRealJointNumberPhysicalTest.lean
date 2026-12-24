import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutPositiveGeometry
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNumberExpansion
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNumberSample
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGeometricIntersection

/-! An exact condition on the original measures alone for the remaining empty label set. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.External MeasureTheory WP.V5.GenuineChildCut WP.Analysis.DifferentialPolynomials
open Leading

namespace Cutting.Numerical

def SampleIdentity : Prop :=
  ∀ g : ℕ, 2 ≤ g →
    ClosedFibre.pointedTotal g = (2 * (g : ℝ) - 2) * ClosedFibre.closedTotal g

theorem samples_iff (P : WP.PsiTheory) : ClosedMass P ↔ SampleIdentity := by
  unfold ClosedMass SampleIdentity
  apply forall_congr'
  intro g
  apply forall_congr'
  intro hg
  have hs : WP.Stable g 0 := by unfold WP.Stable; omega
  rw [← closed_iff P hs,show (0 : Fin 0 → ℝ) = (fun _ => 0) by rfl,
    WP.Geometry.boundaryVolumeModel_zero]
  rfl

theorem physical_test (P : WP.PsiTheory) :
    (∀ (g n : ℕ) (L : Fin n → ℝ), WP.Stable g n → (∀ i, 0 ≤ L i) →
      (actualWPModuliMeasure g n L Set.univ).toReal = WP.boundaryVolumeModel P g n L) ↔
      SampleIdentity := by
  rw [← samples_iff P,← cusp_iff P]
  constructor
  · intro h g n hs
    rw [← WP.Geometry.boundaryVolumeModel_zero]
    exact h _ _ _ hs (fun _ => le_rfl)
  intro h g n L hs hL
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · rw [Subsingleton.elim L (fun _ => 0),WP.Geometry.boundaryVolumeModel_zero]
    exact h g 0 hs
  exact volume P hn hs L hL

theorem common_test (P : WP.PsiTheory) :
    (∀ (g n : ℕ) (L : Fin n → ℝ), WP.Stable g n → (∀ i, 0 ≤ L i) →
      (actualWPModuliMeasure g n L Set.univ).toReal = boundaryValue g n L) ↔
      geometricPsi = P.psi ∧ SampleIdentity := by
  rw [measured_iff_finite,← positive_iff_finite]
  apply and_congr_left
  intro _
  refine ⟨fun H => H.signed_eq P, fun H => positive_iff_primitive.mpr ?_⟩
  intro g m d hg hm hd _
  dsimp only
  rw [H]
  apply Descendant.numerical_boundary P g hg
  intro i hi
  rcases List.mem_cons.mp hi with rfl|h'
  · omega
  exact (hd _ h').1

end Cutting.Numerical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
