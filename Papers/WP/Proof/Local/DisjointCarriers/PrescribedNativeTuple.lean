import Papers.WP.Proof.Local.WordMinimum.Axis
import Papers.WP.Proof.Local.CutTree.DualGraph
import Papers.WP.Proof.Geometry.CoherentPrimitiveTransport.Periodic
import Papers.WP.Proof.Topology.ActualFiniteCutOriginalMarkedData

/-! The same actual PSL geodesics are an ordered native SL-lift cut
with their original lengths, periods, traces and planar complement. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000
open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.DisjointCarriers

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WordMinimum
open WP.V5.Local.CutTree WP.V5.Stage1.PrimitiveTransport
open WP.External.HyperbolicPacking
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.Geometry.HyperbolicModel.FiniteCut


private abbrev rawProjection := WP.Geometry.HyperbolicModel.OrbitSurface.projection

variable (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ))
  [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
  {m : ℕ} (cut : Fin m → PSLAxis Γ)

def prescribedNativeTuple (i : Fin m) : Classes.Primitive l.group :=
  Classes.classOf l.group (nativePrimitiveAxis Γ l (cut i))

omit [DiscreteTopology l.group] in
theorem prescribedNativeTuple_trace (i : Fin m) :
    WP.V5.Task2.CriticalMoving.Joint.liftHomeomorph Γ l ''
      Classes.trace l.group (prescribedNativeTuple Γ l cut i) =
    pslAxisTrace Γ (cut i) := by
  rw [prescribedNativeTuple,Classes.trace_classOf,image_image]
  rfl

omit [DiscreteTopology l.group] in
theorem prescribedNativeTuple_length (i : Fin m) :
    Classes.length l.group (prescribedNativeTuple Γ l cut i) = (cut i).period :=
  Classes.length_classOf l.group (nativePrimitiveAxis Γ l (cut i))

/-- Exact native cut tuple for the original oriented marked WP transport. -/
theorem prescribedNativeTuple_simple_disjoint (hs : IsSimpleCut Γ cut) :
    let κ := prescribedNativeTuple Γ l cut
    Function.Injective κ ∧
      (∀ i, InjOn (rawProjection l.group ∘ (Classes.representative l.group (κ i)).axis)
        (Ico 0 (Classes.length l.group (κ i)))) ∧
      (∀ i j, i ≠ j → Disjoint (Classes.trace l.group (κ i)) (Classes.trace l.group (κ j))) := by
  intro κ
  have hTrace (i : Fin m) := prescribedNativeTuple_trace Γ l cut i
  let Q := WP.V5.Task2.CriticalMoving.Joint.liftHomeomorph Γ l
  refine ⟨?_,?_,?_⟩
  · intro i j he
    by_contra! hne
    have hSame : pslAxisTrace Γ (cut i) = pslAxisTrace Γ (cut j) := by
      rw [← hTrace i,← hTrace j]
      exact congrArg (fun k => Q '' Classes.trace l.group k) he
    have hMem : projection Γ ((cut i).axis 0) ∈ pslAxisTrace Γ (cut i) :=
      ⟨_,mem_range_self 0,rfl⟩
    exact Set.disjoint_left.mp (hs.2 i j hne) hMem (hSame ▸ hMem)
  · intro i
    let a := nativePrimitiveAxis Γ l (cut i)
    let b := Classes.representative l.group (κ i)
    have hRel : conjugateOrInverse a.deck b.deck :=
      (Classes.class_eq_iff l.group _ _).mp (Classes.class_representative l.group (κ i)).symm
    apply (rawAxis_injOn_iff_of_relation l.group a b hRel).mp
    intro s hS t hT he
    apply hs.1 i hS hT
    exact congrArg Q he
  · intro i j hij
    apply Set.disjoint_left.mpr
    intro y hy hz
    have hYi : Q y ∈ pslAxisTrace Γ (cut i) := hTrace i ▸ mem_image_of_mem Q hy
    have hYj : Q y ∈ pslAxisTrace Γ (cut j) := hTrace j ▸ mem_image_of_mem Q hz
    exact Set.disjoint_left.mp (hs.2 i j hij) hYi hYj

/-- Both cut-open sets use the same points of the original plane. -/
theorem prescribedNativeTuple_cutOpen :
    WP.Geometry.HyperbolicModel.FiniteCut.cutOpen l.group (MarkedCut.orderedCut l.group (prescribedNativeTuple Γ l cut)) =
      CutTree.cutOpen Γ cut := by
  classical
  let κ := prescribedNativeTuple Γ l cut
  let Q := WP.V5.Task2.CriticalMoving.Joint.liftHomeomorph Γ l
  have hπ (z : ℍ) : Q (rawProjection l.group z) = projection Γ z := rfl
  have hTrace (i : Fin m) (z : ℍ) :
      rawProjection l.group z ∈ Classes.trace l.group (κ i) ↔
        projection Γ z ∈ pslAxisTrace Γ (cut i) := by
    rw [← prescribedNativeTuple_trace Γ l cut i,← hπ]
    exact Q.injective.mem_set_image.symm
  ext z
  constructor
  · intro hz hCut
    obtain ⟨i,hi⟩ := mem_iUnion.mp hCut
    exact hz ⟨κ i,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩,(hTrace i z).mpr hi⟩
  · intro hz hCut
    obtain ⟨a,ha,ht⟩ := hCut
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
    exact hz (mem_iUnion.mpr ⟨i,(hTrace i z).mp ht⟩)

end WP.V5.Stage1.DisjointCarriers
