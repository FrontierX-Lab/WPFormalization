import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingHolonomyRecursion

/-! Each child inherits the actual old boundary lengths and the incident new neck lengths. -/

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
variable {n : ℕ} {S : Fixed} {r d : ℕ} {w : S.Words} {a : Fin r → PSLAxis S.Source.val}


def inherited (D : MulticurveCutData n r) (c : Fin D.components)
    (L : Fin n → ℝ) (x : Fin r → ℝ) : Fin (D.boundaryCount c) → ℝ := fun i =>
  Sum.elim (fun p => L p.val) (fun p => x p.val.1) ((Fintype.equivFin (D.Boundary c)).symm i)

theorem inherited_order (D : MulticurveCutData n r) (c : Fin D.components)
    (L : Fin n → ℝ) (x : Fin r → ℝ) :
    let Ce := {j : Fin n // D.cuspVertex j = c}
    let Be := {i : Fin r × Fin 2 // D.edgeVertex i = c}
    inherited D c L x ∘ originalPieceCuspWallOrder D c =
      Fin.append (fun i => L ((Fintype.equivFin Ce).symm i).val)
        (fun j => x ((Fintype.equivFin Be).symm j).val.1) := by
  intro Ce Be
  funext i
  refine Fin.addCases ?_ ?_ i
  · intro j
    have h : originalPieceCuspWallOrder D c (Fin.castAdd (Fintype.card Be) j) =
        Fintype.equivFin (D.Boundary c) (.inl ((Fintype.equivFin Ce).symm j)) := by
      simp [originalPieceCuspWallOrder,Ce,Be]
      rfl
    rw [comp_apply,h,inherited,Equiv.symm_apply_apply,Sum.elim_inl,Fin.append_left]
  intro j
  have h : originalPieceCuspWallOrder D c (Fin.natAdd (Fintype.card Ce) j) =
      Fintype.equivFin (D.Boundary c) (.inr ((Fintype.equivFin Be).symm j)) := by
    simp [originalPieceCuspWallOrder,Ce,Be]
    rfl
  rw [comp_apply,h,inherited,Equiv.symm_apply_apply,Sum.elim_inr,Fin.append_right]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed
