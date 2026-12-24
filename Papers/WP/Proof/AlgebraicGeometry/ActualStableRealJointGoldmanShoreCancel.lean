import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanShoreStabilizer

/-! Oppositely oriented half-cuffs cancel in the global product over all components. -/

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

open WP.V5.Task2.CriticalMoving.Joint (lift_action)
open scoped Pointwise
namespace Shore



private theorem total_fibres {ι κ G : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]
    [CommGroup G] (f : ι → κ) (a : ι → G) :
    (∏ k, ∏ x : {i // f i = k}, a x.val) = ∏ i, a i := by
  let w (u : Σ k, {i // f i = k}) := a u.2.val
  exact (Fintype.prod_sigma w).symm.trans ((Equiv.sigmaFiberEquiv f).prod_comp a)

theorem cancel_halfwalls {n r : ℕ} (D : MulticurveCutData n r)
    {G : Type} [CommGroup G] (a : Fin n → G) (b : Fin r → G)
    (h : ∀ c : Fin D.components, (∏ i : {i // D.cuspVertex i = c}, a i.val) *
      (∏ j : {j // D.edgeVertex j = c},
        if finTwoEquiv j.val.2 then (b j.val.1)⁻¹ else b j.val.1) = 1) :
    (∏ i, a i) = 1 := by
  let t (p : Fin r × Fin 2) := if finTwoEquiv p.2 then (b p.1)⁻¹ else b p.1
  have ht : (∏ j, t j) = 1 := by
    rw [Fintype.prod_prod_type]
    apply Finset.prod_eq_one
    intro i _
    rw [Fin.prod_univ_two]
    exact mul_inv_cancel (b i)
  have h' := Finset.prod_eq_one (s := Finset.univ) fun i _ => h i
  rw [Finset.prod_mul_distrib,total_fibres D.cuspVertex a,total_fibres D.edgeVertex t,
    ht,mul_one] at h'
  exact h'

end Shore

end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
