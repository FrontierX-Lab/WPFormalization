import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualPrescribedMarkedMixedPants
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalIdealTrinionPants
import Papers.WP.Proof.Local.DisjointCarriers.PrescribedPantsGraphExistence

/-! Actual ordered trinion stock for a connected graph of three-ended pieces. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Stage1.DisjointCarriers

open WP WP.External WP.V5.GenuineChildCut
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation
open WP.V5.Local.Statements WP.V5.Local.MarkedReference WP.V5.Local.CuspLabels
open WP.V5.Local.BorderedSource WP.V5.CutComponentFamily

private theorem exists_reindexed_marked_trinion
    (R : CofiniteSurfaceGroup) (P : PeripheralSystem R.val 3) (E : ReferencePants R P 0)
    {m : ℕ} (hm : m = 3) (L : Fin m → ℝ) (hL : ∀ i, 0 ≤ L i) :
    Nonempty (BorderedWP.MarkedRepresentation (reindexPeripheral P (finCongr hm)) L) := by
  subst m
  exact exists_actual_prescribed_marked_mixed_pants R P E L hL

/-- Each vertex of a prescribed three-ended graph can be filled from the
same complete reference trinion, keeping its original boundary labels. -/
theorem actual_marked_trivalent_pieces {n r : ℕ} (D : MulticurveCutData n r)
    (hThree : ∀ c, D.boundaryCount c = 3) (x : PositiveLengths r) :
    ∃ (R : CofiniteSurfaceGroup)
      (P : ∀ c, PeripheralSystem R.val (D.boundaryCount c)),
      (∀ c, Nonempty (ReferencePants R (P c) 0)) ∧
        ∀ c, Nonempty (BorderedWP.MarkedRepresentation (P c) (D.boundaryLengths x.val c)) := by
  obtain ⟨R, P, ⟨E⟩⟩ := exists_actual_ideal_trinion_reference_pants
  refine ⟨R, (fun c => reindexPeripheral P (finCongr (hThree c))),
    (fun c => ⟨reindexReferencePants P (finCongr (hThree c)) E⟩), fun c => ?_⟩
  apply exists_reindexed_marked_trinion R P E (hThree c)
  intro i
  unfold MulticurveCutData.boundaryLengths
  split
  · exact le_rfl
  · exact (x.property _).le

/-- Every stable type admits a connected trivalent graph filled with
genuine marked pieces of all prescribed positive internal cuff lengths. -/
theorem actual_marked_pants_graph_for_stable_type
    (g n : ℕ) (h : Stable g n) (x : PositiveLengths (pantsDimension g n)) :
    ∃ D : MulticurveCutData n (pantsDimension g n),
      D.components = 2 * g + n - 2 ∧ D.ConnectedWithin Finset.univ ∧
        (∀ c, D.genus c = 0) ∧ (∀ c, D.boundaryCount c = 3) ∧
          ∃ (R : CofiniteSurfaceGroup)
            (P : ∀ c, PeripheralSystem R.val (D.boundaryCount c)),
            (∀ c, Nonempty (ReferencePants R (P c) 0)) ∧
              ∀ c, Nonempty
                (BorderedWP.MarkedRepresentation (P c) (D.boundaryLengths x.val c)) := by
  obtain ⟨D, hCount, hConn, hGenus, hThree⟩ := exists_prescribed_connected_pants_graph g n h
  exact ⟨D, hCount, hConn, hGenus, hThree, actual_marked_trivalent_pieces D hThree x⟩

end WP.V5.Stage1.DisjointCarriers
