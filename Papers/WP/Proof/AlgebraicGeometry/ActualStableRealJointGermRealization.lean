import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGermProjection
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointRealization

/-! The original intersection interface via pullback on arrow germs.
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
  (f : ∀ g n, WP.Stable g n → GermForgetful g n) (s : SortedDVV)

include H f s in
theorem germ_signed_all (P : WP.PsiTheory) : geometricPsi = P.psi :=
  (signed_identity D H).symm.trans
    (TopPairing.geometricPsi_eq_of_partitionDVV D P
      (by rw [signed_identity D H]; exact geometricPsi_base_zero)
      (by rw [signed_identity D H]; exact geometricPsi_base_one)
      (signed_symmetry D H)
      (by rw [signed_identity D H]; exact fun g d h => (germ_pairings g d h (f _ _ h)).1)
      (by rw [signed_identity D H]; exact fun g d h => (germ_pairings g d h (f _ _ h)).2)
      ((partition_iff D H).mpr s))

def germTheory : WP.PsiTheory where
  psi := geometricPsi
  vanish := geometricPsi_vanish
  symmetry := geometricPsi_symmetry
  base₀ := geometricPsi_base_zero
  base₁ := geometricPsi_base_one
  string := fun g d h => (germ_pairings g d h (f _ _ h)).1
  dilaton := fun g d h => (germ_pairings g d h (f _ _ h)).2
  dvv := by
    rw [germ_signed_all D H f s topologicalPsiTheory]
    exact topologicalPsiTheory.dvv

def germIntersection (P : WP.PsiTheory) : IntersectionRealization.{0} P where
  classes := D
  pure_identification _ _ d hs _ :=
    pure_from_joint D H P (germ_signed_all D H f s P).symm d hs
  kappa_psi_transform :=
    TopPairing.mixedPairing_of_step D P ((signed_identity D H).trans (germ_signed_all D H f s P))
      (TopPairing.kappaStep_of_projection D (projection_of_germs D H f))

theorem germIntersection_classes (P : WP.PsiTheory) :
    (germIntersection D H f s P).classes = D := rfl

theorem germTheory_psi : (germTheory D H f s).psi = geometricPsi := rfl

include H f s in
theorem germ_transform (P : WP.PsiTheory) (d : Fin n → ℕ)
    (hd : ∑ i, d i ≤ WP.dimension g n) :
    actualMixed hr (WP.dimension g n - ∑ i, d i) d /
      (WP.dimension g n - ∑ i, d i).factorial = kappaPsiSum P g (List.ofFn d) := by
  rw [← mixed_identity hr D H]
  exact (germIntersection D H f s P).kappa_psi_transform g n d hr hd


end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
