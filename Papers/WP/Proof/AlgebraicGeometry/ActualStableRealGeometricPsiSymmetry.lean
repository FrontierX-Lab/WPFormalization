import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointPsiPermutation
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealPsiDegreePermutation

/-! The pure geometric integral is invariant under every permutation of the signed list. -/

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

theorem actual_pure_permute (d : Fin n → ℕ) (σ : Equiv.Perm (Fin n)) :
    actualMixed hr 0 (d ∘ σ) = actualMixed hr 0 d :=
  compactMixed_permute hr (actual_compact hr) d σ

theorem geometricPsi_symmetry (g : ℕ) (d e : List ℤ) (h : d.Perm e) :
    geometricPsi g d = geometricPsi g e :=
  geometricPsi_symmetry_of_relabel g (fun hr => actual_pure_permute hr) d e h

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
