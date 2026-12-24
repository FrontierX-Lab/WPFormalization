import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanClosedFamily

/-! Coherent primitives on both adjacent physical chambers. -/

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
variable {R : CofiniteSurfaceGroup} {n : ℕ} {P : PeripheralSystem R.val n}
open WP.V5.Local.MarkedReference
local notation "Word" => Deck R.val
variable (f : Deck R.val → Deck R.val → ℝ)
  (hf : ∀ a b c, barBoundary f a b c = 0)


include hf in
theorem axis_family (a : PSLAxis R.val)
    (ha : InjOn (fun t => WP.V5.Local.Representation.projection R.val (a.axis t)) (Ico 0 a.period))
    (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (P₀ : PeripheralSystem R.val n) :
    let c := prescribedNativeTuple R.val l (fun _ : Fin 1 => a) 0
    ∃ Z, ∀ z ∈ cutOpen l.group {c}, Regional f (cutComponent l.group {c} z) Z := by
  intro c
  let p := fun _ : Fin 1 => a
  have hp : WP.V5.Local.CutTree.IsSimpleCut R.val p :=
    ⟨fun _ => ha,fun i k hi => (hi (Subsingleton.elim i k)).elim⟩
  let κ := prescribedNativeTuple R.val l p
  let hκ := prescribedNativeTuple_simple_disjoint R.val l p hp
  exact singleton_primitive R l κ hκ.1 hκ.2.1 hκ.2.2 (actual_reference_native_finite_area R l) P₀
    f hf

theorem physical_primitive (a : PSLAxis R.val)
    (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (Z : Set ℍ → Deck R.val → ℝ)
    (hZ : let c := prescribedNativeTuple R.val l (fun _ : Fin 1 => a) 0
          ∀ z ∈ cutOpen l.group {c}, Regional f (cutComponent l.group {c} z) Z)
    (C : CutComponent a) : Regional f (componentRegion a C) Z := by
  let c := prescribedNativeTuple R.val l (fun _ : Fin 1 => a) 0
  have h := (singleton_waist_alignment R.val l a).1
  obtain ⟨x,hx⟩ := ConnectedComponents.surjective_coe C
  have hx' : x.val ∈ componentRegion a C := ⟨x,hx,rfl⟩
  have hm : x.val ∈ cutOpen l.group {c} := by
    rw [singleton_native_cut_open_eq_physical R.val l a c h]
    exact x.property
  rw [← singleton_native_chamber_eq_physical_side R.val l a c h C x.val hx']
  exact hZ _ hm

end Shore

end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
