import Papers.WP.Proof.Local.ConformalWitness.SpineComplement.ActualComplement
import Papers.WP.Proof.Topology.FiniteTwoDimensionalCWSingularEuler
import Papers.WP.Proof.Topology.StandardOrientableGenus

/-! True SAME-D homotopy equivalence and singular Euler, with the H2 term
retained and every cell count taken from the actual existing network CW. -/

noncomputable section
open Set Topology

namespace WP.V5.Local.ConformalWitness.ActualHandle

open WP.Critical.ShortConfiguration WP.External.ShortRegularNeighborhoodGeometry
open WP.V5.Stage1.ActiveChambers WP.Topology

variable {X : Type} [MetricSpace X] (N : EmbeddedNetwork.{0,0} X) (D : NeighborhoodData N)

/-- Actual D and its SAME spine, with the original inclusion and retract. -/
def regionHomotopyEquiv : ContinuousMap.HomotopyEquiv D.region N.support where
  toFun := D.retract
  invFun := neighborhoodInclusion N D
  left_inv := ⟨D.deformation.some.toHomotopy.symm⟩
  right_inv := by
    have he : D.retract.comp (neighborhoodInclusion N D) = ContinuousMap.id N.support := by
      exact ContinuousMap.ext (fun p => neighborhood_retract_inclusion N D p)
    rw [he]

/-- Original rational singular Euler of the actual finite graph. The 2-cell
term is zero because this exact CW has no2cells, not by assuming H2=0. -/
theorem network_singularEuler :
    StandardOrientable.singularEuler N.support = (N.vertices.card : ℤ) - Nat.card N.Edge := by
  let := networkCW N
  let := networkCW_finite N
  have hdim (n : ℕ) (hn : 3 ≤ n) : IsEmpty (RelCWComplex.cell (univ : Set N.support) n) :=
    networkCW_high_cells_empty N n (by omega)
  have he := (RationalClassicalCW.finite_two_dimensional_singular_euler N.support hdim).2.2
  let := networkCW_high_cells_empty N 2 (by omega)
  change StandardOrientable.singularEuler N.support = _ at he
  rw [networkCW_zero_cells_card, networkCW_one_cells_card] at he
  simpa using he

/-- All three actual homology degrees transport through the actual homotopy
inverse maps; no named Euler is replaced by a numerical definition. -/
theorem region_singularEuler :
    StandardOrientable.singularEuler D.region = (N.vertices.card : ℤ) - Nat.card N.Edge := by
  have h : StandardOrientable.singularEuler D.region =
      StandardOrientable.singularEuler N.support := by
    unfold StandardOrientable.singularEuler
    rw [RationalHomology.finrank_eq_of_homotopyEquiv (regionHomotopyEquiv N D) 0,
      RationalHomology.finrank_eq_of_homotopyEquiv (regionHomotopyEquiv N D) 1,
      RationalHomology.finrank_eq_of_homotopyEquiv (regionHomotopyEquiv N D) 2]
  exact h.trans (network_singularEuler N)

/-- The actual original one-vertex/two-edge neighborhood has Euler minus1.
The conclusion concerns its genuine H0-H1+H2, not a genus assignment. -/
theorem rose_region_singularEuler (p : X) (hv : N.vertices = {p})
    (he : Nat.card N.Edge = 2) : StandardOrientable.singularEuler D.region = -1 := by
  rw [region_singularEuler N D, hv, Finset.card_singleton, he]
  norm_num

end WP.V5.Local.ConformalWitness.ActualHandle
