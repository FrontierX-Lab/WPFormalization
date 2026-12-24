import Papers.WP.Proof.Geometry.Node.NodeCoordinateEquivalence
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic

/-! The genuine inclusion of the node coordinate ring into two polynomial
branches is module-finite. Its two explicit generators are 1 and (1,0).
No integral-closure or normalization universal property is asserted. -/
noncomputable section
namespace WP.Geometry.NodeBranchFinite
open Polynomial NodeAlgebra

variable (K : Type*) [CommRing K] [IsDomain K]

abbrev BranchProduct := K[X] × K[X]

def branchInclusion : CoordinateRing K →ₐ[K] BranchProduct K :=
  (branchAlgebra K).val.comp (coordinateEquiv K).toAlgHom

scoped instance branchProductAlgebra : Algebra (CoordinateRing K) (BranchProduct K) :=
  (branchInclusion K).toRingHom.toAlgebra

open scoped WP.Geometry.NodeBranchFinite

@[simp] theorem branch_algebraMap (a : CoordinateRing K) :
    algebraMap (CoordinateRing K) (BranchProduct K) a = branchInclusion K a := rfl

theorem branchInclusion_injective : Function.Injective (branchInclusion K) := by
  intro a b h
  exact (coordinateEquiv K).injective (Subtype.ext h)

@[simp] theorem branchInclusion_x : branchInclusion K (xClass K) = (X, 0) :=
  coordinateEquiv_xClass K

@[simp] theorem branchInclusion_y : branchInclusion K (yClass K) = (0, X) :=
  coordinateEquiv_yClass K

def diagonalElement (p : K[X]) : CoordinateRing K :=
  (coordinateEquiv K).symm ⟨(p, p), by simp⟩

@[simp] theorem branchInclusion_diagonal (p : K[X]) :
    branchInclusion K (diagonalElement K p) = (p, p) := by
  exact congrArg Subtype.val ((coordinateEquiv K).apply_symm_apply ⟨(p, p), by simp⟩)

def leftIdempotent : BranchProduct K := (1, 0)

omit [IsDomain K] in
@[simp] theorem leftIdempotent_mul_self : leftIdempotent K * leftIdempotent K =
    leftIdempotent K := by simp [leftIdempotent]

/-- These are actual coefficients in the node ring, with its specified action. -/
theorem branch_decomposition (p : BranchProduct K) :
    diagonalElement K p.2 • (1 : BranchProduct K) +
      diagonalElement K (p.1 - p.2) • leftIdempotent K = p := by
  simp only [Algebra.smul_def, branch_algebraMap, branchInclusion_diagonal]
  apply Prod.ext <;> simp [leftIdempotent]

theorem branch_span :
    Submodule.span (CoordinateRing K) ({1, leftIdempotent K} : Set (BranchProduct K)) = ⊤ := by
  apply top_unique
  intro p _
  rw [← branch_decomposition K p]
  exact Submodule.add_mem _
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

theorem branch_moduleFinite : Module.Finite (CoordinateRing K) (BranchProduct K) := by
  classical
  refine Module.Finite.of_fg_top ⟨{1, leftIdempotent K}, ?_⟩
  simpa only [Finset.coe_insert, Finset.coe_singleton] using branch_span K

theorem branch_ringHomFinite : (branchInclusion K).toRingHom.Finite := by
  let := branch_moduleFinite K
  exact Module.Finite.of_fg_top (Module.Finite.fg_top (R := CoordinateRing K))

theorem branch_integral (p : BranchProduct K) : IsIntegral (CoordinateRing K) p := by
  let := branch_moduleFinite K
  exact IsIntegral.of_finite (CoordinateRing K) p

theorem branch_ringHomIntegral : (branchInclusion K).toRingHom.IsIntegral :=
  (branch_ringHomFinite K).to_isIntegral

end WP.Geometry.NodeBranchFinite
