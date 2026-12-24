import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanShoreStabilizer

/-! A singleton chamber adjacent to a lifted line is a translated physical side. -/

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



variable (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ))
  [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]

theorem aligned_region (a : PSLAxis Γ) (S : CutSides a) (c : Classes.Primitive l.group)
    (hc : Classes.trace l.group c = OrbitSurface.projection l.group '' range a.axis)
    (u : l.group) (hWall : axisLift l.group c u = axisWall a)
    (hs : InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group c).axis)
      (Ico 0 (Classes.length l.group c)))
    (z : ℍ) (hz : z ∈ cutOpen l.group {c}) (v : l.group)
    (hv : axisLift l.group c v ⊆ frontier (pieceDomain l.group {c} z)) :
    ∃ C : CutComponent a, (C = S.left ∨ C = S.right) ∧
      componentRegion a C = l.equivalence (u * v⁻¹) • cutComponent l.group {c} z := by
  let d := u * v⁻¹
  let H : ℍ ≃ₜ ℍ := Homeomorph.smul d
  have he : H '' cutComponent l.group {c} z = cutComponent l.group {c} (d • z) :=
    FiniteCut.image_cutComponent l.group {c} d z hz
  have ht : H '' axisLift l.group c v = axisLift l.group c u := by
    change d • v • range (Classes.representative l.group c).axis =
      u • range (Classes.representative l.group c).axis
    rw [← mul_smul,show d * v = u by simp [d]]
  have hF : axisLift l.group c u ⊆ frontier (pieceDomain l.group {c} (d • z)) := by
    have h := image_mono (f := (H : ℍ → ℍ)) hv
    rw [ht,H.image_frontier,pieceDomain,H.image_closure,he] at h
    exact h
  have hZ := (cutOpen_invariant l.group {c} d z).mpr hz
  have hC : ∃ C : CutComponent a, (C = S.left ∨ C = S.right) ∧ d • z ∈ componentRegion a C := by
    rcases singleton_native_incident_chamber_is_physical_side_at_lift Γ l a S c hc u
      hWall hs (d • z) hZ hF with h | h
    · exact ⟨_,Or.inl rfl,h⟩
    · exact ⟨_,Or.inr rfl,h⟩
  obtain ⟨C,hSide,hMem⟩ := hC
  refine ⟨C,hSide,?_⟩
  rw [← singleton_native_chamber_eq_physical_side Γ l a c hc C (d • z) hMem,← he]
  exact congrArg (fun g : ℍ → ℍ => g '' cutComponent l.group {c} z)
    (funext (lift_action Γ l d)).symm

end Shore

end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
