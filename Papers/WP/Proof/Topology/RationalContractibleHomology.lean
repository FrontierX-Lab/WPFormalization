import Papers.WP.Proof.Topology.RationalFiniteDiscreteHomology
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Convex

noncomputable section
open CategoryTheory Limits Set Metric

namespace WP.Topology.RationalHomology

/-- The hom is the actual singular augmentation, not a chosen numerical-rank map. -/
def contractibleH0Iso (X : Type) [TopologicalSpace X] [ContractibleSpace X] :
    group X 0 ≅ coefficient :=
  asIso ((TopCat.of X).singularHomology₀ε coefficient)

@[simp] theorem contractibleH0Iso_hom (X : Type) [TopologicalSpace X]
    [ContractibleSpace X] : (contractibleH0Iso X).hom =
      (TopCat.of X).singularHomology₀ε coefficient := rfl

/-- Genuine contraction to Unit transports positive-degree zero homology. -/
theorem isZero_positive_of_contractible (X : Type) [TopologicalSpace X]
    [ContractibleSpace X] (n : ℕ) (hn : n ≠ 0) : IsZero (group X n) := by
  obtain ⟨e⟩ := ContractibleSpace.hequiv_unit X
  exact (isZero_positive_of_totallyDisconnected Unit n hn).of_iso (homotopyEquivIso e n)

theorem finite_of_contractible (X : Type) [TopologicalSpace X] [ContractibleSpace X]
    (n : ℕ) : Module.Finite ℚ (group X n) := by
  by_cases hn : n = 0
  · subst n
    exact (contractibleH0Iso X).symm.toLinearEquiv.finiteDimensional
  · let : Subsingleton (group X n) := ModuleCat.isZero_iff_subsingleton.mp
      (isZero_positive_of_contractible X n hn)
    infer_instance

theorem finrank_zero_contractible (X : Type) [TopologicalSpace X] [ContractibleSpace X] :
    Module.finrank ℚ (group X 0) = 1 := by
  rw [(contractibleH0Iso X).toLinearEquiv.finrank_eq]
  exact Module.finrank_self ℚ

/-- The exact max-norm closed unit ball used by the classical CW characteristic maps. -/
abbrev unitDisk (d : ℕ) := closedBall (0 : Fin d → ℝ) 1

instance unitDisk_contractible (d : ℕ) : ContractibleSpace (unitDisk d) :=
  (convex_closedBall (0 : Fin d → ℝ) 1).contractibleSpace ⟨0, by simp⟩

def unitDiskH0Iso (d : ℕ) : group (unitDisk d) 0 ≅ coefficient :=
  contractibleH0Iso (unitDisk d)

theorem unitDisk_positive_isZero (d n : ℕ) (hn : n ≠ 0) :
    IsZero (group (unitDisk d) n) := isZero_positive_of_contractible (unitDisk d) n hn

theorem unitDisk_finite (d n : ℕ) : Module.Finite ℚ (group (unitDisk d) n) :=
  finite_of_contractible (unitDisk d) n

theorem unitDisk_finrank_zero (d : ℕ) : Module.finrank ℚ (group (unitDisk d) 0) = 1 :=
  finrank_zero_contractible (unitDisk d)

end WP.Topology.RationalHomology
