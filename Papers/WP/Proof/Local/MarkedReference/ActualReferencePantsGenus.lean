import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualPantsCutTrivalence
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.PantsGraphCuspSlides
import Papers.WP.Proof.Geometry.ActualFiniteCutInteriorSimpleCatalogue
import Papers.WP.Proof.Local.CoreEndsDictionary.BoundaryLabels
import Papers.WP.Proof.Geometry.NativeQuotientGeometry.Area
import Papers.WP.Proof.Spectral.Funnel.CuspClasses.PeripheralCuspClassEquivalence

/-! The prescribed actual reference pants decomposition determines the
geometric genus of its own cofinite matrix lift. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Topology

namespace WP.V5.Local.MarkedReference

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.Joint
open WP.V5.Local.CoreSL WP.V5.Local.CoreEndsDictionary
open WP.V5.Spectral.ActualCuspCountProof
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut
open FiniteCut.GlobalFactory FiniteCut.MarkedCut

/-- The source reference has finite area on this same original matrix lift. -/
theorem actual_reference_native_finite_area (R : CofiniteSurfaceGroup) (l : SL2Lift (Deck R.val))
    [DiscreteTopology l.group] [IsCancelSMul l.group ℍ] :
    OrbitSurface.area l.group univ ≠ ⊤ := by
  have h := (WP.V5.Stage1.NativeQuotient.liftForward_measurePreserving R.val l).measure_preimage
    (MeasurableSet.univ.nullMeasurableSet)
  rw [preimage_univ] at h
  exact h.trans_ne R.property.2

/-- The ordered primitive classes and actual component topology of the
given reference pants decomposition on its literal native quotient. -/
structure ActualReferencePantsCut (R : CofiniteSurfaceGroup) (l : SL2Lift (Deck R.val))
    [DiscreteTopology l.group] [IsCancelSMul l.group ℍ] {n g : ℕ}
    {P : PeripheralSystem R.val n} (pants : ReferencePants R P g) where
  classes : Fin (WP.V5.Local.Statements.pantsDimension g n) → Classes.Primitive l.group
  class_eq : ∀ i, classes i = Classes.classOf l.group (axisToNative R.val l (pants.axis i))
  injective : Function.Injective classes
  simple : ∀ i, InjOn (OrbitSurface.projection l.group ∘
    (Classes.representative l.group (classes i)).axis) (Ico 0 (Classes.length l.group (classes i)))
  disjoint : ∀ i j, i ≠ j → Disjoint (Classes.trace l.group (classes i))
    (Classes.trace l.group (classes j))
  component_count : Nat.card (Components l.group (orderedCut l.group classes)) = 2*g+n-2
  component_topology : ∀ v : Components l.group (orderedCut l.group classes),
    Nonempty (componentImage l.group (orderedCut l.group classes) v ≃ₜ PantsInterior)

set_option maxHeartbeats 1400000 in
/-- Transport the given physical reference axes and their actual cut
components across the native quotient homeomorphism. -/
def actualReferencePantsCut (R : CofiniteSurfaceGroup) (l : SL2Lift (Deck R.val))
    [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    {n g : ℕ} (P : PeripheralSystem R.val n)
    (pants : ReferencePants R P g) : ActualReferencePantsCut R l pants := by
  classical
  let E := quotientHomeomorph R.val l
  let A (i : Fin (WP.V5.Local.Statements.pantsDimension g n)) := axisToNative R.val l (pants.axis i)
  let κ (i : Fin (WP.V5.Local.Statements.pantsDimension g n)) := Classes.classOf l.group (A i)
  have hTrace (i : Fin (WP.V5.Local.Statements.pantsDimension g n)) :
      E '' Classes.trace l.group (κ i) = curveTrace (pants.axis i) := by
    change E '' Classes.trace l.group (Classes.classOf l.group (A i)) = _
    rw [Classes.trace_classOf, Set.image_image]
    rfl
  have hD (i j : Fin (WP.V5.Local.Statements.pantsDimension g n)) (hne : i ≠ j) :
      Disjoint (Classes.trace l.group (κ i)) (Classes.trace l.group (κ j)) := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    have hx' : E x ∈ curveTrace (pants.axis i) := (hTrace i) ▸ mem_image_of_mem E hx
    have hy' : E x ∈ curveTrace (pants.axis j) := (hTrace j) ▸ mem_image_of_mem E hy
    exact Set.disjoint_left.mp (pants.disjoint i j hne) hx' hy'
  have hi : Function.Injective κ := by
    intro i j hij
    by_contra hne
    have h := Set.disjoint_left.mp (hD i j hne)
    let x := OrbitSurface.projection l.group ((Classes.representative l.group (κ i)).axis 0)
    have hx : x ∈ Classes.trace l.group (κ i) :=
      mem_image_of_mem _ (mem_range_self 0)
    exact h hx (hij ▸ hx)
  have hS (i : Fin (WP.V5.Local.Statements.pantsDimension g n)) :
      InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group (κ i)).axis)
        (Ico 0 (Classes.length l.group (κ i))) := by
    apply projectedAxis_simple_of_same_class l.group (A i)
      (Classes.representative l.group (κ i)) (Classes.class_representative l.group (κ i)).symm
    intro s hs t ht he
    exact pants.simple i hs ht (congrArg E he)
  let F := orderedCut l.group κ
  have hCut (x : OrbitSurface l.group) :
      x ∈ complement l.group F ↔ E x ∈ surfaceCutComplement pants.axis := by
    change x ∉ cutTrace l.group F ↔ ∀ i, E x ∉ curveTrace (pants.axis i)
    constructor
    · intro hx i hi'
      apply hx
      rw [← hTrace i] at hi'
      obtain ⟨y,hy,he⟩ := hi'
      exact ⟨κ i,Finset.mem_image.mpr ⟨i,Finset.mem_univ i,rfl⟩,(E.injective he) ▸ hy⟩
    · intro hx he
      obtain ⟨c,hc,hxc⟩ := he
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hc
      exact hx i ((hTrace i) ▸ mem_image_of_mem E hxc)
  let J := E.subtype hCut
  let c := componentEquiv J
  have hCount : Nat.card (Components l.group F) = 2*g+n-2 := by
    exact (Nat.card_congr (c.trans pants.componentCount)).trans (Nat.card_fin _)
  have hTopo (v : Components l.group F) :
      Nonempty (componentImage l.group F v ≃ₜ PantsInterior) := by
    let S := {w : complement l.group F | ConnectedComponents.mk w = v}
    let G : componentImage l.group F v ≃ₜ S := {
      toFun x := by
        let w : complement l.group F := ⟨x.val,ambient_image_subset l.group F _ x.property⟩
        exact ⟨w,(componentImage_iff l.group F v w).mp x.property⟩
      invFun y := ⟨y.val.val,(componentImage_iff l.group F v y.val).mpr y.property⟩
      left_inv _ := rfl
      right_inv _ := rfl
      continuous_toFun := by
        exact (continuous_subtype_val.subtype_mk _).subtype_mk _
      continuous_invFun := by
        exact (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
    let K : S ≃ₜ SurfaceComponentPoints pants.axis (c v) := J.subtype (fun x => by
      change ConnectedComponents.mk x = v ↔ ConnectedComponents.mk (J x) = c v
      rw [← componentEquiv_mk]
      exact c.injective.eq_iff.symm)
    obtain ⟨T⟩ := pants.componentTopology (c v)
    exact ⟨G.trans (K.trans T)⟩
  exact ⟨κ,fun _ => rfl,hi,hS,hD,hCount,hTopo⟩

/-- The supplied original reference genus agrees with the actual native finite-type genus. -/
theorem actual_reference_geometricGenus (R : CofiniteSurfaceGroup) (l : SL2Lift (Deck R.val))
    [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (hf : OrbitSurface.area l.group univ ≠ ⊤) {n g : ℕ} (P : PeripheralSystem R.val n)
    (pants : ReferencePants R P g) : CompleteFiniteType.geometricGenus l.group hf = g := by
  let C := actualReferencePantsCut R l P pants
  exact actual_reference_genus_of_pants_components l.group C.classes C.injective C.simple C.disjoint hf
    (peripheralCuspClassEquiv R.val l P) pants.stable C.component_count C.component_topology

open WP.V5.BoundaryRelabelProposal in
/-- The actual reference cut realizes all cusp permutations by finite
sequences of elementary side incidences on its original labelled graph. -/
theorem actual_reference_pants_boundary_permutation (R : CofiniteSurfaceGroup)
    (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (hf : OrbitSurface.area l.group univ ≠ ⊤) {n g : ℕ} (P : PeripheralSystem R.val n)
    (pants : ReferencePants R P g) (σ : Equiv.Perm (Fin n)) :
    let C := actualReferencePantsCut R l P pants
    let D := cutData l.group C.classes C.injective C.simple C.disjoint hf
      (peripheralCuspClassEquiv R.val l P)
    Relation.ReflTransGen cuspSlide (multicurveIncidence D)
      (relabelCuspSlots (multicurveIncidence D) σ) := by
  dsimp only
  let C := actualReferencePantsCut R l P pants
  let β := peripheralCuspClassEquiv R.val l P
  apply finite_cusp_slides_realize_boundary_permutation
  · exact cut_connected l.group C.classes C.injective C.simple C.disjoint hf β
  · intro a
    exact (actual_pants_cut_boundaryCount_eq_three l.group C.classes C.injective C.simple C.disjoint
      hf β pants.stable rfl C.component_count C.component_topology a).1

#print axioms actual_reference_geometricGenus
#print axioms actual_reference_pants_boundary_permutation

end WP.V5.Local.MarkedReference
