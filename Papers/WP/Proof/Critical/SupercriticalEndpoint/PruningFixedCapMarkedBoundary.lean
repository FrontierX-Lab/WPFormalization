import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningFixedCapAmbientMask
import Papers.WP.Proof.Local.BorderedSource.NativeMarkedCutBoundary

/-! The native root on the single inherited boundary is mapped to the
literal original waist, on the same closed original pruning block. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000
open Set MeasureTheory Topology
open scoped UpperHalfPlane MatrixGroups ENNReal Classical

namespace WP.V5.Stage1.PruningAttachment

open WP WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry WP.V5.PreassignedCut WP.V5.EndpointCuts
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.CoreSL WP.V5.Stage1.CoherentLift
open WP.V5.Local.BorderedSource
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut ConvexDomain GlobalFactory
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.RetainedCapBudget WP.V5.Stage1.LeafNeighborhood

universe u v w z
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G}
  (A : AmbientRealization H) (T : MulticurveTopology.{u,v,w,z} G H)
  (AC : AmbientCurveCompatibility A T) (Cuts : ActualCutRealizationData A T AC.complete_domain)
  {g n r : ℕ} (o : T.Orbit g n r) (X : G.Moduli g n (fun _ => 0))
  (κ : Fin r → H.Primitive g n X) (ho : T.orbitMem o X κ)
  (l : SL2Lift (sourceDeck (A.model g n X).surface))

local notation "B" => A.model g n X
local notation "hc" => AC.complete_domain g n X
local instance capMarkedBoundaryDiscrete : DiscreteTopology l.group := source_lift_discrete (B).surface l
local instance capMarkedBoundaryFree : IsCancelSMul l.group ℍ := source_lift_free (B).surface l

local notation "E" i => cutClasses (BorderedGeometry.surface B) hc (BorderedGeometry.curves B) l
  (physicalCut A X (fun _ : Fin 1 => κ i))
local notation "hf" => source_lift_finite_area (BorderedGeometry.surface B) hc l

/-- Transport the original one-waist chart into the original WP surface.
The marked native root stays on the actual inherited waist and the
whole closed image is exactly the selected original pruning block. -/
theorem original_marked_cap_closed_embedding_and_waist
    (i : Fin r) (U : Finset (Fin (T.cut o).components))
    (z : ℍ) (hz : z ∈ cutOpen l.group (E i))
    (hs : ∀ c ∈ E i, InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group c).axis)
      (Ico 0 (Classes.length l.group c)))
    (hd : ∀ c ∈ E i, ∀ d ∈ E i, c ≠ d → Disjoint (Classes.trace l.group c) (Classes.trace l.group d))
    (hOne : (OriginalBD.borderedGeometry l.group (E i) z hz hf hs hd).boundaries = 1)
    (hOpen : sourceImage B hc l (E i) z = pruningBlock (Cuts.cut o X κ ho) U \ pruningTrace A κ i)
    {Γ : WP.V5.Local.Representation.SurfaceGroup} {Y : BorderedGeometry.{u,w}}
    (Ccut : CoreCoordinateRealization (finiteCutQuotientSurface l.group hf (E i) hs hd z hz) Γ)
    (Cnative : CoreCoordinateRealization Y.surface Γ) (y : Y.surface.Point) (hy : y ∈ intrinsicBoundary Y) :
    let φ := sourceIsometry (B).surface hc l
    let f := φ ∘ closedPieceAmbientMap l.group (E i) z ∘ (Ccut.point ∘ Cnative.point.symm)
    IsClosedEmbedding f ∧ range f = pruningBlock (Cuts.cut o X κ ho) U ∧
      f y ∈ pruningTrace A κ i := by
  intro φ f
  let a := A.primitiveEquiv g n X (κ i)
  let d := primitiveEquiv (B).surface hc (B).curves l a
  have hEq : (E i) = {d} := by
    ext c
    simp [physicalCut,cutClasses,d,a]
  have hWaist : φ '' cutTrace l.group (E i) = pruningTrace A κ i := by
    have hSingleton : cutTrace l.group {d} = Classes.trace l.group d := by
      ext y
      simp [cutTrace]
    rw [hEq,hSingleton]
    exact primitiveEquiv_trace (B).surface hc (B).curves l a
  let p := closedPieceAmbientMap l.group (E i) z ∘ (Ccut.point ∘ Cnative.point.symm)
  obtain ⟨hEmb,hRange,hRoot⟩ := nativeMarkedCut_one_boundary_geometry l.group hf
    (E i) hs hd z hz Ccut Cnative hOne
  refine ⟨φ.toHomeomorph.isClosedEmbedding.comp hEmb,?_,?_⟩
  · change range (φ ∘ p) = _
    rw [range_comp,hRange]
    change φ.toHomeomorph '' closure (ambientComponentImage l.group (E i) z) = _
    rw [φ.toHomeomorph.image_closure]
    change closure (sourceImage B hc l (E i) z) = _
    rw [hOpen]
    exact closure_pruningBlock_sdiff (ho:=ho) AC Cuts U i
  · rw [← hWaist]
    exact ⟨p y, hRoot (mem_image_of_mem _ hy), rfl⟩

end WP.V5.Stage1.PruningAttachment
