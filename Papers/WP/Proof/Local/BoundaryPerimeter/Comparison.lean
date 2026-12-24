import Papers.WP.Proof.Local.CoreMarking.Boundary
import Papers.WP.Proof.Local.CoreSL.Quotient
import Papers.WP.Proof.Local.WordMinimum.Axis
import Papers.WP.Proof.Geometry.ActualConvexBoundaryPrimitiveClasses
import Papers.WP.Proof.Geometry.FinitelyGeneratedCore.Geometry

/-! Two complete physical boundary catalogues of the SAME actual PSL core
have the same total length. Matching is by their actual connected components,
not by an assumed equality of their labels, axes, lengths or witnesses. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical BigOperators
namespace WP.V5.BoundaryPerimeter
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.CoreMarking
open WP.V5.Local.CoreSL WP.V5.Local.WordMinimum WP.V5.Stage1
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.Geometry.HyperbolicModel.ConvexDomain

/-- The canonical ACTUAL-component matching, including empty catalogues. -/
def matching {Gamma : SurfaceGroup} {k m : ℕ}
    (B : BoundarySystem Gamma k) (C : BoundarySystem Gamma m) : Fin k ≃ Fin m :=
  B.componentIndex.trans C.componentIndex.symm

@[simp] theorem matching_component {Gamma : SurfaceGroup} {k m : ℕ}
    (B : BoundarySystem Gamma k) (C : BoundarySystem Gamma m) (i : Fin k) :
    C.componentIndex (matching B C i)=B.componentIndex i := by
  simp [matching]

/-- The point selected by B lies on C's matched PHYSICAL primitive trace,
by the complete trace/component law, not an ambient-shadow comparison. -/
theorem matched_point_mem_trace {Gamma : SurfaceGroup} {k m : ℕ}
    (B : BoundarySystem Gamma k) (C : BoundarySystem Gamma m) (i : Fin k) :
    projection Gamma ((B.axis i).axis 0) ∈ pslAxisTrace Gamma (C.axis (matching B C i)) := by
  apply (C.trace_component (matching B C i) (boundaryPoint Gamma (B.axis i) (B.frontier i))).mpr
  change B.componentIndex i=C.componentIndex (matching B C i)
  exact (matching_component B C i).symm

local instance (Gamma : SurfaceGroup) : IsCancelSMul Gamma.val.group ℍ :=
  UniformPrimitiveProof.free_psl_of_discrete_torsionFree Gamma.val.group Gamma.property.2
local instance (Gamma : SurfaceGroup) (l : SL2Lift Gamma.val.group) : DiscreteTopology l.group :=
  CoherentLift.lift_discrete Gamma.val.group l
local instance (Gamma : SurfaceGroup) (l : SL2Lift Gamma.val.group) : IsCancelSMul l.group ℍ :=
  CoherentLift.lift_free Gamma.val.group l

/-- Same physical component gives the original primitive unoriented class
in the SAME coherent quotient. The existing proof uses boundary-line
uniqueness and primitive deck conjugacy/inversion, with no desired metric
identity supplied as a premise. No compactness or finite-area assumption. -/
theorem matched_native_class (Gamma : SurfaceGroup) (l : SL2Lift Gamma.val.group)
    (hgeo : LocallyGeodesicBoundary (CoreCover.coreDomain Gamma.val.group))
    {k m : ℕ} (B : BoundarySystem Gamma k) (C : BoundarySystem Gamma m) (i : Fin k) :
    Classes.classOf l.group (nativePrimitiveAxis Gamma l (B.axis i))=
      Classes.classOf l.group (nativePrimitiveAxis Gamma l (C.axis (matching B C i))) := by
  apply boundary_axes_same_class l.group (CoreCover.coreDomain Gamma.val.group)
    (FGCore.core_invariant Gamma.val.group l) hgeo
  · exact B.frontier i
  · exact C.frontier (matching B C i)
  · obtain ⟨z,⟨t,rfl⟩,he⟩ := matched_point_mem_trace B C i
    have heSL : OrbitSurface.projection l.group ((C.axis (matching B C i)).axis t)=
        OrbitSurface.projection l.group ((B.axis i).axis 0) := by
      apply (quotientHomeomorph Gamma l).injective
      exact he
    refine ⟨OrbitSurface.projection l.group ((B.axis i).axis 0),?_,?_⟩
    · exact ⟨(B.axis i).axis 0,⟨0,rfl⟩,rfl⟩
    · exact ⟨(C.axis (matching B C i)).axis t,⟨t,rfl⟩,heSL⟩

/-- Termwise equality follows from the actual primitive class period
invariance; neither catalogue's period is assumed equal to the other's. -/
theorem matched_length (Gamma : SurfaceGroup) (l : SL2Lift Gamma.val.group)
    (hgeo : LocallyGeodesicBoundary (CoreCover.coreDomain Gamma.val.group))
    {k m : ℕ} (B : BoundarySystem Gamma k) (C : BoundarySystem Gamma m) (i : Fin k) :
    B.lengths i=C.lengths (matching B C i) := by
  have he:=congrArg (Classes.length l.group) (matched_native_class Gamma l hgeo B C i)
  simpa only [Classes.length_classOf,nativePrimitiveAxis_period,BoundarySystem.lengths] using he

/-- Total perimeter is independent of the COMPLETE boundary catalogue of
this same core. Actual components, primitive classes and periods determine it. -/
theorem sum_lengths_eq (Gamma : SurfaceGroup) (l : SL2Lift Gamma.val.group)
    (hgeo : LocallyGeodesicBoundary (CoreCover.coreDomain Gamma.val.group))
    {k m : ℕ} (B : BoundarySystem Gamma k) (C : BoundarySystem Gamma m) :
    (∑ i : Fin k, B.lengths i)=∑ i : Fin m, C.lengths i := by
  calc
    (∑ i : Fin k, B.lengths i) = ∑ i : Fin k, C.lengths (matching B C i) :=
      Finset.sum_congr rfl (fun i _ => matched_length Gamma l hgeo B C i)
    _ = ∑ i : Fin m, C.lengths i := Equiv.sum_comp (matching B C) C.lengths

/-- Direct consumer for the original FG native-bound witness and ANY other
complete calibrated catalogue on the SAME Gamma. The required local geometry
is supplied by the pre-existing approved ordinary FG-core theorem internally.
This does not assume either desired perimeter equality or WP integrability. -/
theorem sum_lengths_eq_of_finitely_generated (Gamma : SurfaceGroup) (l : SL2Lift Gamma.val.group)
    (hfg : Gamma.val.group.FG) (hnc : ¬IsCyclic Gamma.val.group)
    {k m : ℕ} (B : BoundarySystem Gamma k) (C : BoundarySystem Gamma m) :
    (∑ i : Fin k, B.lengths i)=∑ i : Fin m, C.lengths i :=
  sum_lengths_eq Gamma l
    (StrongFGCore.Classical.finitelyGenerated_core_geometry Gamma.val.group l hfg hnc).2.1 B C
end WP.V5.BoundaryPerimeter
