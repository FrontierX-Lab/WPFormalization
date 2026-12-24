import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutLowMass
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutOddStep
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutThetaStep
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGeometricIntersection

/-! Identify the positive cohomological mass law with the geometric primitive boundary. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.External MeasureTheory WP.V5.GenuineChildCut WP.Analysis.DifferentialPolynomials
open Leading


namespace Cutting

theorem of_coeff (g : ℕ) (h : CoeffLaw g) (x : ℝ) (L : List ℝ)
    (hc : 2 ≤ WP.complexity g (L.length + 1)) :
    lifted g (x :: L) = x * finiteStep g x L := by
  refine weightedStep_eq g L.length ?_ x L rfl
  intro d hd
  cases d with
  | nil => simp at hd
  | cons p d =>
    have he : d.length = L.length := by simpa using hd
    rw [← he] at hc
    exact (lifted_test g h p d hc).symm.trans (extract_lifted _ _)

theorem finite_of_primitive (b : Descendant.PrimitiveBoundary) : FiniteLaw :=
  fun g x L hc _ _ => of_coeff g (all_coeff b g) x L hc

theorem positive_iff_primitive : MassIdentity ↔ Descendant.PrimitiveBoundary :=
  positive_iff_finite.trans ⟨primitive_of_finite,finite_of_primitive⟩

theorem low_law (g : ℕ) (x : ℝ) (L : List ℝ) (hg : g ≤ 1)
    (hc : 2 ≤ WP.complexity g (L.length + 1)) (hx : 0 < x) (hp : ∀ t ∈ L, 0 < t) :
    paired g (x :: L) = step paired g x L :=
  (step_iff g hx L hc hp).mpr (of_coeff g (low_coeff hg) x L hc)

theorem low_volume {g n : ℕ} (hg : g ≤ 1) (hs : WP.Stable g n)
    (L : Fin n → ℝ) (hL : ∀ i, 0 ≤ L i) :
    (actualWPModuliMeasure g n L Set.univ).toReal = boundaryValue g n L :=
  low_mass low_law hg hs L hL

end Cutting

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
