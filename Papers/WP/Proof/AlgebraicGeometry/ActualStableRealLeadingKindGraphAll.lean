import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingKindWords
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingWaistCut

/-! Realization of every valid ordered complement, including spheres and tori. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function
open scoped UpperHalfPlane MatrixGroups

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed

open WP.V5.GenuineChildCut WP.V5.CutComponentFamily WP.V5.Local.CutTree
open WP WP.External WP.External.HyperbolicPacking WP.V5.Stage1.DisjointCarriers
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.CoreMarking
open WP.V5.Local.BorderedSource WP.V5.Local.WPSource WP.V5.Local.MarkedReference
open WP.V5.Local.CuspLabels WP.V5.ReindexedCut WP.V5.ActualCutFibre WP.V5.BoundaryRelabelProposal
open WP.V5.Spectral.ActualCuspCountProof
open WP.V5.Stage1.CoherentLift WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut MarkedCut GlobalFactory
open ConvexDomain PhysicalCuspLabels
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicModel.CompleteFiniteType
open WP.Geometry.HyperbolicGaussBonnet
open WP.Topology.StandardOrientable

open WP.Geometry.HyperbolicGaps.Normal.BasedPair
variable {S : Fixed} {r d : ℕ} {w : S.Words} {a : Fin r → PSLAxis S.Source.val}


open WP.V5.Local.Statements
namespace Trinion

variable {i : Fin S.n} {L : List ℝ}
local notation "Γ" => S.Source.val

theorem joined_kind_positive (B : BoundaryList S i L) (hg : 0 < S.g) :
    ∃ (P : Star S.g i (joined_data S i)),
      Star.Outer (S := S) (joined_data S i) i ∧ P.profile B = none := by
  let D := joined_data S i
  have hr : D.cuspVertex i = (0 : Fin 2) := by simp [D,joined_data]
  have hh : D.ConnectedWithin Finset.univ := by
    apply star_connected (S := S) (D := D) (0 : Fin 2) (fun _ => rfl)
    intro a
    change Fin 2 at a
    fin_cases a
    · exact Or.inl rfl
    exact Or.inr ⟨0,rfl⟩
  let P : Star S.g i D :=
    { side := fun _ => 0
      near := fun _ => hr.symm
      outer := fun _ => by rw [hr]; exact (show (1 : Fin 2) ≠ 0 by decide)
      zero := by rw [hr]; rfl
      connected := hh
      euler := by
        change (∑ a : Fin 2, (![0,S.g-1] : Fin 2 → ℕ) a) + 2 + 1 = S.g + 2
        simp only [Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one]
        omega }
  refine ⟨P,?_,?_⟩
  · intro t
    by_cases ht : t = i <;> simp [joined_data,ht]
  rw [Star.profile,dite_eq_left (show P.far 0 = P.far 1 from rfl)]


theorem kind_graph_all (B : BoundaryList S i L) (k : Kind S.g L)
    (h : k = none → 0 < S.g) (hk : ¬ vacant (kindData S.g L k)) :
    ∃ (D : MulticurveCutData S.n 2) (T : Star S.g i D),
      (∀ c, WP.Stable (D.genus c) (D.boundaryCount c)) ∧
      D.boundaryCount (D.cuspVertex i) = 3 ∧ T.profile B = k := by
  by_cases hg : 2 ≤ S.g
  · exact kind_graph hg B k hk
  have hh : ∃ (D : MulticurveCutData S.n 2) (T : Star S.g i D),
      Star.Outer (S := S) D i ∧ T.profile B = k := by
    rcases k with _|⟨g,A⟩
    · exact ⟨_,joined_kind_positive B (h rfl)⟩
    exact ⟨_,split_kind B g A⟩
  obtain ⟨D,P,h',rfl⟩ := hh
  exact ⟨D,P,stable_profile B P h' hk,root_valence P h',rfl⟩

end Trinion
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed
