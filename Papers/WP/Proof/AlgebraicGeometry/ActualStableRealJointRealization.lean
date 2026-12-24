import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointRecursions
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCuspFamily

/-! Produce the original intersection interface on the given stable geometric family.
The numerical theory is not used to define the integrals. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale
variable {g n : ℕ} (hr : 2 < 2 * g + n)


open WP.External WP.Analysis.DifferentialPolynomials

variable (D : ∀ g n, DMClasses.{0} g n) (H : OnJointAtlas D)
  (f : ∀ g n, WP.Stable g n → LogForgetful g n) (s : SortedDVV)

include H f s in
theorem signed_all (P : WP.PsiTheory) : geometricPsi = P.psi :=
  comparison D H (fun j k h => (f j k h).degrees) s P

def jointTheory : WP.PsiTheory where
  psi := geometricPsi
  vanish := geometricPsi_vanish
  symmetry := geometricPsi_symmetry
  base₀ := geometricPsi_base_zero
  base₁ := geometricPsi_base_one
  string := joint_string (fun j k h => (f j k h).degrees)
  dilaton := joint_dilaton (fun j k h => (f j k h).degrees)
  dvv := by
    rw [signed_all D H f s topologicalPsiTheory]
    exact topologicalPsiTheory.dvv

def intersection (P : WP.PsiTheory) : IntersectionRealization.{0} P where
  classes := D
  pure_identification _ _ d hs _ :=
    pure_from_joint D H P (signed_all D H f s P).symm d hs
  kappa_psi_transform :=
    TopPairing.mixedPairing_of_step D P ((signed_identity D H).trans (signed_all D H f s P))
      (TopPairing.kappaStep_of_projection D (projection_of_charts D H f))

theorem intersection_classes (P : WP.PsiTheory) : (intersection D H f s P).classes = D := rfl

theorem jointTheory_psi : (jointTheory D H f s).psi = geometricPsi := rfl

include H f s in
theorem actual_transform (P : WP.PsiTheory) (d : Fin n → ℕ)
    (hd : ∑ i, d i ≤ WP.dimension g n) :
    actualMixed hr (WP.dimension g n - ∑ i, d i) d /
      (WP.dimension g n - ∑ i, d i).factorial = kappaPsiSum P g (List.ofFn d) := by
  rw [← mixed_identity hr D H]
  exact (intersection D H f s P).kappa_psi_transform g n d hr hd


end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
