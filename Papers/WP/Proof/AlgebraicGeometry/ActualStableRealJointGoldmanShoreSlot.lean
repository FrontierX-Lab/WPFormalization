import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanShoreNative

/-! The unique positive boundary slot and the remaining cusp slots at a one-sided vertex. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource

namespace Physical.Holonomy.Goldman.Periods

open Pieces Pieces.Moving.FibreIntegral Physical.Liouville BorderedWP Origin
open scoped Matrix.Norms.Elementwise


open WP WP.External WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal
  WP.V5.Local.ConformalWitness.ScreenedFiniteCap
open WP.V5.Local.CoreMarking WP.V5.Local.CoreCover WP.V5.Local.CuspLabels
open WP.V5.Stage1.DisjointCarriers WP.V5.Stage1.CoherentLift WP.V5.Spectral.ActualCuspCountProof
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut
open WP.Geometry.HyperbolicCusps
open scoped UpperHalfPlane MatrixGroups

open WP.V5.ActualCutFibre WP.V5.ReindexedCut WP.External.HyperbolicPacking
open FiniteCut.GlobalFactory WP.V5.Local.Statements WP.V5.Local.BorderedSource

namespace Shore


theorem sole_slot {n r : ℕ} (D : MulticurveCutData n r)
    (s : Fin r × Fin 2) (hf : Fintype.card {j // D.edgeVertex j = D.edgeVertex s} = 1)
    (x : Fin r → ℝ) (hx : ∀ i, 0 < x i) :
    let c := D.edgeVertex s
    let j := Fintype.equivFin (D.Boundary c) (Sum.inr ⟨s,rfl⟩)
    0 < D.boundaryLengths x c j ∧ ∀ i, i ≠ j →
      D.boundaryLengths x c i = 0 ∧ ∃ z : {k // D.cuspVertex k = c},
        i = Fintype.equivFin (D.Boundary c) (Sum.inl z) := by
  intro c j
  constructor
  · simp only [j, MulticurveCutData.boundaryLengths, Equiv.symm_apply_apply]
    exact hx _
  intro i hi
  obtain ⟨y,rfl⟩ := (Fintype.equivFin (D.Boundary c)).surjective i
  rcases y with z | z
  · exact ⟨by simp only [MulticurveCutData.boundaryLengths, Equiv.symm_apply_apply],z,rfl⟩
  have hs := Fintype.card_eq_one_iff.mp hf
  obtain ⟨u,hu⟩ := hs
  exact (hi (congrArg (fun a => Fintype.equivFin (D.Boundary c) (Sum.inr a))
    ((hu z).trans (hu ⟨s,rfl⟩).symm))).elim

end Shore

end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
