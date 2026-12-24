import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealGeometricPsiOne
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointProjection
import Papers.WP.Proof.External.Classical.ActualGeometricPartitionTheory

/-! Comparison of the geometric list with any solution of DVV, using only
the relative chart degrees and one pivot on each remaining partition. -/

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


open WP.External

variable (D : ∀ g n, DMClasses.{0} g n) (H : OnJointAtlas D)
    (f : ∀ g n, WP.Stable g n → ForgetfulDegrees g n)

def SortedDVV : Prop :=
  ∀ (g pivot : ℕ) (d : List ℤ), 2 ≤ g → 2 ≤ pivot →
    ((pivot : ℤ) :: d).Pairwise (· ≤ ·) → d.length + 1 ≤ 3 * g - 3 →
    ((pivot : ℤ) :: d).sum = 3 * (g : ℤ) - 3 + ((pivot : ℤ) :: d).length →
    WP.weighted geometricPsi g ((pivot : ℤ) :: d) = WP.dvvRHS geometricPsi g pivot d

include f in
theorem joint_string (g : ℕ) (d : List ℤ) (hs : WP.Stable g d.length) :
    geometricPsi g (0 :: d) =
      ∑ j ∈ Finset.range d.length, geometricPsi g (d.set j (d[j]! - 1)) :=
  (forgetful_pairings g d hs (f g d.length hs)).1

include f in
theorem joint_dilaton (g : ℕ) (d : List ℤ) (hs : WP.Stable g d.length) :
    geometricPsi g (1 :: d) = (2 * (g : ℝ) - 2 + d.length) * geometricPsi g d :=
  (forgetful_pairings g d hs (f g d.length hs)).2

include H in
theorem partition_iff : TopPairing.GeometricPartitionDVV D ↔ SortedDVV := by
  unfold TopPairing.GeometricPartitionDVV
  rw [signed_identity D H]
  rfl

variable (s : SortedDVV)

include H f s

theorem signed_comparison (P : WP.PsiTheory) : TopPairing.geometricPsi D = P.psi :=
  TopPairing.geometricPsi_eq_of_partitionDVV D P
    (by rw [signed_identity D H]; exact geometricPsi_base_zero)
    (by rw [signed_identity D H]; exact geometricPsi_base_one)
    (signed_symmetry D H)
    (by rw [signed_identity D H]; exact joint_string f)
    (by rw [signed_identity D H]; exact joint_dilaton f)
    ((partition_iff D H).mpr s)

theorem comparison (P : WP.PsiTheory) : geometricPsi = P.psi :=
  (signed_identity D H).symm.trans (signed_comparison D H f s P)


end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
