import Papers.WP.Proof.Geometry.Node.ProjectiveBranchNormalStalks
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.Topology.Connected.Basic

/-! The original Proj K[Fin 2] scheme is integral. Its actual zero homogeneous
prime is relevant and has closure the whole projective line. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace WP.Geometry.ProjectiveLineGeometry
open AlgebraicGeometry CategoryTheory
open ProjectiveNodeComponents
open scoped WP.Geometry.ProjectiveNodeComponents
variable (K : Type*) [Field K]

/-- The actual relevant homogeneous zero prime in the unchanged P¹. -/
def genericPoint : projectiveLine K where
  asHomogeneousIdeal := ⊥
  isPrime := by
    change (⊥ : Ideal (LineAmbient K)).IsPrime
    infer_instance
  not_irrelevant_le := by
    intro h
    have hv : MvPolynomial.X (0 : Fin 2) ∈ HomogeneousIdeal.irrelevant (lineGrading K) :=
      HomogeneousIdeal.mem_irrelevant_of_mem _ Nat.zero_lt_one (MvPolynomial.isHomogeneous_X K 0)
    have hz := h hv
    change MvPolynomial.X (0 : Fin 2) = 0 at hz
    exact MvPolynomial.X_ne_zero 0 hz

theorem genericPoint_closure : closure ({genericPoint K} : Set (projectiveLine K)) = Set.univ := by
  rw [← ProjectiveSpectrum.zeroLocus_vanishingIdeal_eq_closure,
    ProjectiveSpectrum.vanishingIdeal_singleton]
  exact ProjectiveSpectrum.zeroLocus_bot (lineGrading K)

theorem projectiveLine_irreducible : IrreducibleSpace (projectiveLine K) := by
  rw [irreducibleSpace_def]
  change IsIrreducible (Set.univ : Set (projectiveLine K))
  rw [← genericPoint_closure K]
  exact isIrreducible_singleton.closure

theorem projectiveLine_reduced : IsReduced (projectiveLine K) := by
  let : ∀ p : projectiveLine K, IsDomain ((projectiveLine K).presheaf.stalk p) :=
    fun p => (ProjectiveBranchCover.projectiveLine_stalk_normal K p).1
  apply isReduced_of_isReduced_stalk

theorem projectiveLine_integral : IsIntegral (projectiveLine K) := by
  let : IrreducibleSpace (projectiveLine K) := projectiveLine_irreducible K
  let : IsReduced (projectiveLine K) := projectiveLine_reduced K
  exact isIntegral_of_irreducibleSpace_of_isReduced (projectiveLine K)

theorem projectiveLine_connected : ConnectedSpace (projectiveLine K) := by
  let : IrreducibleSpace (projectiveLine K) := projectiveLine_irreducible K
  infer_instance

theorem complexProjectiveLine_integral : IsIntegral (projectiveLine ℂ) := projectiveLine_integral ℂ

end WP.Geometry.ProjectiveLineGeometry
