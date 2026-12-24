import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualFinerComplementHomeomorph
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualSingleCuffPresentation
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualSimpleCuffSides
import Papers.WP.Proof.Local.MarkedReference.ActualReferencePantsGenus
import Papers.WP.Proof.Geometry.ActualFinitePrimitive.Finite

/-! An elementary native change produces genuine original reference pants,
including the literal separating or HNN presentation of every new cuff. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000
open Set Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP.External.HyperbolicPacking WP.External.ShortLoopStraighteningGeometry
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut ConvexDomain FreeLoops
open FiniteCut.MarkedCut FiniteCut.GlobalFactory FiniteCut.RegionCompletion
open WP.Geometry.HyperbolicCusps

section Native
variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
variable {r k : ℕ} (κ : Fin r → Classes.Primitive Δ) (ι : Fin k ↪ Fin r)

omit [DiscreteTopology Δ] [IsCancelSMul Δ ℍ] in
private theorem complement_ordered_omit (e : Fin r) (hOmit : ∀ j : Fin r, j ∉ range ι ↔ j = e) :
    complement Δ (orderedCut Δ κ) =
      complement Δ (orderedCut Δ (κ ∘ ι)) \ Classes.trace Δ (κ e) := by
  classical
  ext p
  change (p ∉ cutTrace Δ (orderedCut Δ κ)) ↔
    p ∉ cutTrace Δ (orderedCut Δ (κ ∘ ι)) ∧ p ∉ Classes.trace Δ (κ e)
  constructor
  · intro hp
    refine ⟨?_,fun he => hp ⟨κ e,Finset.mem_image.mpr ⟨e,Finset.mem_univ e,rfl⟩,he⟩⟩
    rintro ⟨d,hd,hpd⟩
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hd
    exact hp ⟨κ (ι i),Finset.mem_image.mpr ⟨ι i,Finset.mem_univ (ι i),rfl⟩,hpd⟩
  · rintro ⟨hp,he⟩ ⟨d,hd,hpd⟩
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hd
    by_cases hi : i = e
    · exact he (hi ▸ hpd)
    · obtain ⟨j,rfl⟩ := not_not.mp (fun hn => hi ((hOmit i).mp hn))
      exact hp ⟨κ (ι j),Finset.mem_image.mpr ⟨j,Finset.mem_univ j,rfl⟩,hpd⟩

variable {n : ℕ} (hi : Injective κ)
variable (hs : ∀ i, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ (κ i)).axis)
  (Ico 0 (Classes.length Δ (κ i))))
variable (hd : ∀ i j, i ≠ j → Disjoint (Classes.trace Δ (κ i)) (Classes.trace Δ (κ j)))
variable (hf : OrbitSurface.area Δ univ ≠ ⊤) (β : Fin n ≃ ParabolicCuspClass Δ)

local notation "D" => cutData Δ κ hi hs hd hf β
local notation "K" => orderedCut Δ (κ ∘ ι)
local notation "η" => MarkedCut.componentEquiv Δ (κ ∘ ι) (hi.comp ι.injective) (fun i => hs (ι i))
  (fun i j h => hd (ι i) (ι j) (ι.injective.ne h)) hf β
local notation "parent" => nativeOrderedParentLabel Δ κ hi hs hd hf β ι
local notation "vAt" j:max => (D).edgeVertex j
local notation "W" e:max => componentImage Δ K ((η).symm (parent (vAt (e,0))))

/-- The exact elementary native changed cut has the same whole open
complement topology as the old cut, by its actual local marked chart. -/
theorem actual_ordered_replacement_complement_homeomorph
    (e : Fin r) (hOmit : ∀ j : Fin r, j ∉ range ι ↔ j = e)
    (hNe : (vAt (e,0)) ≠ (vAt (e,1)))
    (hPants : ∀ a : Fin (D).components, (D).genus a = 0 ∧ (D).boundaryCount a = 3) :
    ∃ (κ' : Fin r → Classes.Primitive Δ) (hI : Injective κ')
      (hS : ∀ i, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ (κ' i)).axis)
        (Ico 0 (Classes.length Δ (κ' i))))
      (hD : ∀ i j, i ≠ j → Disjoint (Classes.trace Δ (κ' i)) (Classes.trace Δ (κ' j))),
      κ' ∘ ι = κ ∘ ι ∧ κ' e ≠ κ e ∧
      (cutData Δ κ' hI hS hD hf β).edgeVertex (e,0) ≠
        (cutData Δ κ' hI hS hD hf β).edgeVertex (e,1) ∧
      Nonempty (↥(complement Δ (orderedCut Δ κ)) ≃ₜ ↥(complement Δ (orderedCut Δ κ'))) := by
  obtain ⟨a,_,hInside,hClass,_,⟨M⟩,κ',hI,hS,hD,hAt,hKeep,hNe'⟩ :=
    actual_ordered_cuff_replacement_geodesic_crosses_twice_with_marked_refinement Δ κ hi hs hd hf β ι
      e hOmit hNe hPants
  let z := lift Δ K ((η).symm (parent (vAt (e,0))))
  have hA : Classes.trace Δ (κ e) ⊆ W e := by
    rw [native_ordered_single_cuff_chamber_decomposition Δ κ hi hs hd hf β ι e hOmit]
    exact subset_union_right
  have hB : Classes.trace Δ (κ' e) ⊆ W e := by
    rw [hAt,Classes.trace_classOf,←primitive_loop_trace_image]
    exact hInside
  have hNew : (primitiveLoop Δ a).trace = Classes.trace Δ (κ' e) := by
    rw [primitive_loop_trace_image,hAt,Classes.trace_classOf]
  obtain ⟨H,hH⟩ := M.exists_cuff_image_homeomorph
  rw [hNew] at hH
  have h := original_finer_complements_homeomorph_of_local_change
    (ambient_image_subset Δ K z) (relative_image_clopen Δ K z (lift_mem Δ K _)) hA hB H hH
  refine ⟨κ',hI,hS,hD,hKeep,hAt.symm ▸ hClass,hNe',?_⟩
  rw [complement_ordered_omit Δ κ ι e hOmit,
    complement_ordered_omit Δ κ' ι e hOmit,hKeep]
  exact h

end Native

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.CoreSL WP.V5.Local.BorderedSource WP.V5.Local.MarkedReference
open WP.V5.Spectral.ActualCuspCountProof

section PSL
variable (R : CofiniteSurfaceGroup) (l : SL2Lift (Deck R.val))
  [DiscreteTopology l.group] [IsCancelSMul l.group ℍ] {n g : ℕ}
  (P : PeripheralSystem R.val n) (D : ReferencePants R P g)
local notation "m" => WP.V5.Local.Statements.pantsDimension g n
local notation "Q" => quotientHomeomorph R.val l

private def physicalAxes (κ : Fin m → Classes.Primitive l.group) (i : Fin m) : PSLAxis R.val :=
  axisToPSL R.val l (Classes.representative l.group (κ i))

omit [DiscreteTopology l.group] in
private theorem physicalAxes_trace (κ : Fin m → Classes.Primitive l.group) (i : Fin m) :
    Q '' Classes.trace l.group (κ i) = curveTrace (physicalAxes R l κ i) := by
  change Q '' (OrbitSurface.projection l.group '' range (Classes.representative l.group (κ i)).axis) = _
  rw [image_image]
  rfl

omit [DiscreteTopology l.group] in
private def complementHomeomorph (a : Fin m → PSLAxis R.val)
    (κ : Fin m → Classes.Primitive l.group) (hA : ∀ i, Q '' Classes.trace l.group (κ i) = curveTrace (a i)) :
    ↥(complement l.group (orderedCut l.group κ)) ≃ₜ SurfaceCutPoint a := by
  classical
  refine (Q).subtype (fun x => ?_)
  change x ∉ cutTrace l.group (orderedCut l.group κ) ↔ ∀ i, Q x ∉ curveTrace (a i)
  constructor
  · intro hx i he
    rw [←hA i] at he
    obtain ⟨y,hy,hef⟩ := he
    exact hx ⟨κ i,Finset.mem_image.mpr ⟨i,Finset.mem_univ i,rfl⟩,((Q).injective hef) ▸ hy⟩
  · rintro hx ⟨d,hd,he⟩
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hd
    exact hx i ((hA i) ▸ mem_image_of_mem Q he)

/-- Assemble the genuinely chosen based PSL primitive axes as a new
reference decomposition from the actual two native complement spaces. -/
theorem original_reference_pants_of_native_complement_homeomorph
    (κ κ' : Fin m → Classes.Primitive l.group)
    (a : Fin m → PSLAxis R.val)
    (hOld : ∀ j, Q '' Classes.trace l.group (κ j) = curveTrace (D.axis j))
    (hNew : ∀ j, Q '' Classes.trace l.group (κ' j) = curveTrace (a j))
    (hSimple : ∀ j, InjOn (projection R.val ∘ (a j).axis) (Ico 0 (a j).period))
    (hDisj : ∀ i j, i ≠ j → Disjoint (Classes.trace l.group (κ' i)) (Classes.trace l.group (κ' j)))
    (H : ↥(complement l.group (orderedCut l.group κ)) ≃ₜ ↥(complement l.group (orderedCut l.group κ'))) :
    ∃ E : ReferencePants R P g, E.axis = a ∧ Nonempty (SurfaceCutPoint D.axis ≃ₜ SurfaceCutPoint E.axis) := by
  classical
  let G := ((complementHomeomorph R l D.axis κ hOld).symm.trans H).trans
    (complementHomeomorph R l a κ' hNew)
  let E := WP.V5.Local.CoreSL.componentEquiv G
  have hTopo (c : SurfaceCutComponent a) : Nonempty (SurfaceComponentPoints a c ≃ₜ PantsInterior) := by
    obtain ⟨B⟩ := D.componentTopology (E.symm c)
    let F : SurfaceComponentPoints D.axis (E.symm c) ≃ₜ SurfaceComponentPoints a c :=
      G.subtype (fun q => by
        rw [←componentEquiv_mk]
        exact E.eq_symm_apply)
    exact ⟨F.symm.trans B⟩
  have hApart (i j : Fin m) (hij : i ≠ j) : Disjoint (curveTrace (a i)) (curveTrace (a j)) := by
    rw [←hNew i,←hNew j]
    exact (hDisj i j hij).image (Q).injective.injOn subset_union_left subset_union_right
  let sides (i : Fin m) : CutSides (a i) :=
    Classical.choice (actual_simple_psl_cuff_sides R.val (a i) (hSimple i))
  let D' : ReferencePants R P g :=
    { stable := D.stable
      axis := a
      simple := hSimple
      disjoint := hApart
      componentCount := E.symm.trans D.componentCount
      componentTopology := hTopo
      sides := sides
      presentation := fun i => actual_single_cuff_has_presentation R.val (a i) (sides i) (hSimple i) }
  exact ⟨D',rfl,⟨G⟩⟩

/-- The geometric change constructs a genuine full original reference
decomposition with the other original cuffs retained. -/
theorem original_reference_pants_exists_of_native_elementary_replacement {k : ℕ}
    (ι : Fin k ↪ Fin m) (e : Fin m) (hOmit : ∀ j : Fin m, j ∉ range ι ↔ j = e)
    (hf : OrbitSurface.area l.group univ ≠ ⊤)
    (hNe : let C := actualReferencePantsCut R l P D
      let T := cutData l.group C.classes C.injective C.simple C.disjoint hf
        (peripheralCuspClassEquiv R.val l P)
      T.edgeVertex (e,0) ≠ T.edgeVertex (e,1)) :
    ∃ E : ReferencePants R P g,
      (∀ j : Fin m, j ≠ e → curveTrace (E.axis j) = curveTrace (D.axis j)) ∧
      curveTrace (E.axis e) ≠ curveTrace (D.axis e) ∧
      Nonempty (SurfaceCutPoint D.axis ≃ₜ SurfaceCutPoint E.axis) := by
  classical
  let C := actualReferencePantsCut R l P D
  let β := peripheralCuspClassEquiv R.val l P
  have hPants := actual_pants_cut_boundaryCount_eq_three l.group C.classes C.injective C.simple C.disjoint
    hf β D.stable rfl C.component_count C.component_topology
  obtain ⟨κ',hI,hS,hD,hKeep,hChange,_,⟨H⟩⟩ := actual_ordered_replacement_complement_homeomorph
    l.group C.classes ι C.injective C.simple C.disjoint hf β e hOmit hNe
    (fun v => ⟨(hPants v).2,(hPants v).1⟩)
  let a := physicalAxes R l κ'
  have hOld (i : Fin m) : Q '' Classes.trace l.group (C.classes i) = curveTrace (D.axis i) := by
    rw [C.class_eq i,Classes.trace_classOf,image_image]
    rfl
  have hNew (i : Fin m) : Q '' Classes.trace l.group (κ' i) = curveTrace (a i) :=
    physicalAxes_trace R l κ' i
  have hSimple (i : Fin m) : InjOn (projection R.val ∘ (a i).axis) (Ico 0 (a i).period) := by
    intro s hs t ht he
    apply hS i hs ht
    exact (Q).injective he
  obtain ⟨P',hAxis,hG⟩ := original_reference_pants_of_native_complement_homeomorph R l P D
    C.classes κ' a hOld hNew hSimple hD H
  refine ⟨P',?_,?_,hG⟩
  · intro j hj
    rw [hAxis]
    obtain ⟨i,rfl⟩ := not_not.mp (fun hn => hj ((hOmit j).mp hn))
    have he : κ' (ι i) = C.classes (ι i) := congrFun hKeep i
    change curveTrace (a (ι i)) = curveTrace (D.axis (ι i))
    rw [←hNew,←hOld,he]
  · rw [hAxis]
    change curveTrace (a e) ≠ curveTrace (D.axis e)
    rw [←hNew,←hOld]
    intro he
    have hTr := (Q).injective.image_injective he
    exact hChange (WP.V5.Stage1.FinitePrimitive.primitive_trace_injective l.group hTr)

end PSL

#print axioms actual_ordered_replacement_complement_homeomorph
#print axioms original_reference_pants_of_native_complement_homeomorph
#print axioms original_reference_pants_exists_of_native_elementary_replacement

end WP.V5.BoundaryRelabelProposal
