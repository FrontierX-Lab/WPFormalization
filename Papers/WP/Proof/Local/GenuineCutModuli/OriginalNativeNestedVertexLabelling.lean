import Papers.WP.Proof.Local.GenuineCutModuli.OriginalNativeChamberOrbitRepresentatives
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalNativePeripheralVertex
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualNestedDownstairsVertices
import Papers.WP.Proof.Geometry.ActualOrderedCoarseGenus

/-! The relative fine components of one real child have precisely the
native fine labels assigned to that coarse chamber by the actual gluing. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.GenuineChildCut

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.CutNielsen WP.V5.Local.CutTree
open WP.V5.Stage1.DisjointCarriers WP.V5.Spectral.ActualCuspCountProof
open WP.V5.BoundaryRelabelProposal
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut.GlobalFactory FiniteCut.MarkedCut
open WP.Geometry.HyperbolicCusps

variable (R : CofiniteSurfaceGroup) (l : SL2Lift (Deck R.val))
  [DiscreteTopology l.group] [IsCancelSMul l.group ℍ] {n r : ℕ}
  (P : PeripheralSystem R.val n) (κ : Fin r → Classes.Primitive l.group) (hi : Injective κ)
  (hs : ∀ e, InjOn (WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group ∘
    (Classes.representative l.group (κ e)).axis) (Ico 0 (Classes.length l.group (κ e))))
  (hd : ∀ i j, i ≠ j → Disjoint (Classes.trace l.group (κ i)) (Classes.trace l.group (κ j)))
  (hf : WP.Geometry.HyperbolicModel.OrbitSurface.area l.group univ ≠ ⊤)

local notation "Γ" => R.val
local notation "b" => nativeReferencePSLAxis Γ l ∘ κ
local notation "β" => peripheralCuspClassEquiv Γ l P
local notation "D" => cutData l.group κ hi hs hd hf β
local notation "F" => orderedCut l.group κ
local notation "F'" => orderedCut l.group (prescribedNativeTuple Γ l b)
local notation "V" c:max => originalNativeRegluingChamber R l P κ hi hs hd hf c

omit [DiscreteTopology l.group] [IsCancelSMul l.group ℍ] in
private theorem castNativeFactoryVertex (S T : Finset (Classes.Primitive l.group))
    (e : S = T) (z : ℍ) (hS : z ∈ FiniteCut.cutOpen l.group S)
    (hT : z ∈ FiniteCut.cutOpen l.group T) :
    Equiv.cast (congrArg (Components l.group) e) (factoryVertex l.group S z hS) =
      factoryVertex l.group T z hT := by
  subst T
  rfl

private theorem castNativeCuspVertex (S T : Finset (Classes.Primitive l.group))
    (e : S = T) (p : ParabolicCuspClass l.group) :
    Equiv.cast (congrArg (Components l.group) e) (cuspVertex l.group S p) = cuspVertex l.group T p := by
  subst T
  rfl

private theorem castNativeSideVertex
    (κ₁ κ₂ : Fin r → Classes.Primitive l.group) (h : κ₁ = κ₂)
    (h₁ : Injective κ₁) (h₂ : Injective κ₂)
    (s₁ : ∀ e, InjOn (WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group ∘
      (Classes.representative l.group (κ₁ e)).axis) (Ico 0 (Classes.length l.group (κ₁ e))))
    (s₂ : ∀ e, InjOn (WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group ∘
      (Classes.representative l.group (κ₂ e)).axis) (Ico 0 (Classes.length l.group (κ₂ e))))
    (d₁ : ∀ i j, i ≠ j → Disjoint (Classes.trace l.group (κ₁ i)) (Classes.trace l.group (κ₁ j)))
    (d₂ : ∀ i j, i ≠ j → Disjoint (Classes.trace l.group (κ₂ i)) (Classes.trace l.group (κ₂ j)))
    (e : Fin r × Fin 2) :
    Equiv.cast (congrArg (fun κ => Components l.group (orderedCut l.group κ)) h)
      (sideVertex l.group κ₁ h₁ s₁ d₁ e) = sideVertex l.group κ₂ h₂ s₂ d₂ e := by
  subst κ₂
  rfl

/-- Number the actual PSL downstairs components in the same native order. -/
def originalNativeNumberedDownstairsVertex : DownstairsVertex Γ b ≃ Fin (D).components :=
  ((Equiv.cast (congrArg (Components l.group) (show F = F' by
      rw [prescribedNativeTuple_nativeReferencePSLAxis Γ l κ]))).trans
    (originalNativeCutDownstairsVertexEquiv Γ l b)).symm.trans
      (componentEquiv l.group κ hi hs hd hf β)

local notation "N" => originalNativeNumberedDownstairsVertex R l P κ hi hs hd hf

/-- A point in the actual lifted region reads the same numbered vertex. -/
theorem originalNativeNumberedDownstairsVertex_at_point (v : Vertex Γ b) (z : ℍ)
    (hz : z ∈ componentRegion Γ b v) (hF : z ∈ FiniteCut.cutOpen l.group F) :
    N (downstairsComponent Γ b v) =
      componentEquiv l.group κ hi hs hd hf β (factoryVertex l.group F z hF) := by
  let e : F = F' := by rw [prescribedNativeTuple_nativeReferencePSLAxis Γ l κ]
  let E := (Equiv.cast (congrArg (Components l.group) e)).trans
    (originalNativeCutDownstairsVertexEquiv Γ l b)
  change componentEquiv l.group κ hi hs hd hf β (E.symm (downstairsComponent Γ b v)) = _
  apply congrArg (componentEquiv l.group κ hi hs hd hf β)
  apply E.injective
  rw [E.apply_symm_apply]
  change _ = originalNativeCutDownstairsVertexEquiv Γ l b
    (Equiv.cast (congrArg (Components l.group) e) (factoryVertex l.group F z hF))
  rw [castNativeFactoryVertex R l F F' e z hF ((prescribedNativeTuple_cutOpen Γ l b).symm ▸ hz.1)]
  exact (originalNativeCutDownstairsVertexEquiv_factoryVertex Γ l b v z hz).symm

/-- The chosen native lift has exactly its declared downstairs label. -/
theorem originalNativeNumberedDownstairsVertex_regluing (c : Fin (D).components) :
    N (downstairsComponent Γ b (V c)) = c := by
  let J := componentEquiv l.group κ hi hs hd hf β
  let z := FiniteCut.GlobalFactory.lift l.group F (J.symm c)
  have hz : z ∈ FiniteCut.cutOpen l.group F := lift_mem l.group F (J.symm c)
  have hV : z ∈ componentRegion Γ b (V c) := ⟨_,rfl⟩
  have hEq : factoryVertex l.group F z hz = J.symm c := by
    apply (componentImage_iff l.group F (J.symm c) _).mp
    exact ⟨z,FiniteCut.mem_cutComponent l.group F z hz,rfl⟩
  rw [originalNativeNumberedDownstairsVertex_at_point R l P κ hi hs hd hf (V c) z hV hz,hEq]
  exact J.apply_symm_apply c

/-- The original labelled ambient cusp is read at any fine lifted
region stabilized by a signed based word in that same cusp class. -/
theorem originalNativeNumberedDownstairsVertex_of_cusp_word (j : Fin n)
    (v : Vertex Γ b) (d : Deck Γ) (h : pslConjugateOrInverse (P.generator j) d)
    (hdv : componentAction Γ b d v = v) :
    N (downstairsComponent Γ b v) = (D).cuspVertex j := by
  let p := peripheralPrimitive Γ l P j
  have hp : l.equivalence p.val = P.generator j := l.equivalence.apply_symm_apply _
  let e : F = F' := by rw [prescribedNativeTuple_nativeReferencePSLAxis Γ l κ]
  have h' := original_native_cusp_vertex_of_signed_fixed_word Γ l b
    (nativeReferencePSLAxes_simple Γ l κ hs hd) p v d (hp.symm ▸ h) hdv
  change originalNativeCutDownstairsVertexEquiv Γ l b (cuspVertex l.group F' (β j)) = _ at h'
  change N (downstairsComponent Γ b v) = componentEquiv l.group κ hi hs hd hf β (cuspVertex l.group F (β j))
  rw [←h',←castNativeCuspVertex R l F F' e (β j)]
  let E := (Equiv.cast (congrArg (Components l.group) e)).trans
    (originalNativeCutDownstairsVertexEquiv Γ l b)
  change componentEquiv l.group κ hi hs hd hf β (E.symm (E (cuspVertex l.group F (β j)))) = _
  rw [E.symm_apply_apply]

/-- The same numbered native correspondence reads each raw half-side. -/
theorem originalNativeNumberedDownstairsVertex_of_native_half_side (i : Fin r) (j : Fin 2) :
    let H := prescribedNativeTuple_simple_disjoint Γ l b (nativeReferencePSLAxes_simple Γ l κ hs hd)
    N (originalNativeCutDownstairsVertexEquiv Γ l b
      (sideVertex l.group (prescribedNativeTuple Γ l b) H.1 H.2.1 H.2.2 (i,j))) =
        (D).edgeVertex (i,j) := by
  intro H
  let h := (prescribedNativeTuple_nativeReferencePSLAxis Γ l κ).symm
  let E := (Equiv.cast (congrArg (fun κ' => Components l.group (orderedCut l.group κ')) h)).trans
    (originalNativeCutDownstairsVertexEquiv Γ l b)
  change originalNativeNumberedDownstairsVertex R l P κ hi hs hd hf
      (originalNativeCutDownstairsVertexEquiv Γ l b (sideVertex l.group _ H.1 H.2.1 H.2.2 (i,j))) =
    componentEquiv l.group κ hi hs hd hf β (sideVertex l.group κ hi hs hd (i,j))
  rw [←castNativeSideVertex R l κ (prescribedNativeTuple Γ l b) h hi H.1 hs H.2.1 hd H.2.2 (i,j)]
  change componentEquiv l.group κ hi hs hd hf β (E.symm (E (sideVertex l.group κ hi hs hd (i,j)))) = _
  rw [E.symm_apply_apply]

variable {k : ℕ} (ι : Fin k ↪ Fin r)

local notation "a" => nativeReferencePSLAxis Γ l ∘ (κ ∘ ι)
local notation "E" => orderedCut l.group (κ ∘ ι)
local notation "gi" => hi.comp ι.injective
local notation "gs" => fun i : Fin k => hs (ι i)
local notation "gd" => fun (i j : Fin k) h => hd (ι i) (ι j) (ι.injective.ne h)
local notation "Q" => cutData l.group (κ ∘ ι) gi gs gd hf β
local notation "U" c:max => originalNativeRegluingChamber R l P (κ ∘ ι) gi gs gd hf c
local notation "N₀" => originalNativeNumberedDownstairsVertex R l P (κ ∘ ι) gi gs gd hf
local notation "parent" => nativeOrderedParentLabel l.group κ hi hs hd hf β ι

omit [DiscreteTopology l.group] in
private theorem actualNativeNestedOpen : CutTree.cutOpen Γ b ⊆ CutTree.cutOpen Γ a := by
  intro z hz
  change projection Γ z ∉ downstairsCut Γ a
  intro h
  obtain ⟨i,hi⟩ := mem_iUnion.mp h
  exact hz (mem_iUnion.mpr ⟨ι i,hi⟩)

private theorem original_native_nested_parent_at_point (v : Vertex Γ b) (u : Vertex Γ a)
    (z : ℍ) (hv : z ∈ componentRegion Γ b v) (hu : z ∈ componentRegion Γ a u) :
    parent (N (downstairsComponent Γ b v)) = N₀ (downstairsComponent Γ a u) := by
  have hFOpen : FiniteCut.cutOpen l.group F = CutTree.cutOpen Γ b := by
    have hEq := prescribedNativeTuple_cutOpen Γ l b
    rw [prescribedNativeTuple_nativeReferencePSLAxis Γ l κ] at hEq
    exact hEq
  have hEOpen : FiniteCut.cutOpen l.group E = CutTree.cutOpen Γ a := by
    have hEq := prescribedNativeTuple_cutOpen Γ l a
    rw [prescribedNativeTuple_nativeReferencePSLAxis Γ l (κ ∘ ι)] at hEq
    exact hEq
  have hF : z ∈ FiniteCut.cutOpen l.group F := hFOpen.symm ▸ hv.1
  have hE : z ∈ FiniteCut.cutOpen l.group E := hEOpen.symm ▸ hu.1
  rw [originalNativeNumberedDownstairsVertex_at_point R l P κ hi hs hd hf v z hv hF,
    originalNativeNumberedDownstairsVertex_at_point R l P (κ ∘ ι) gi gs gd hf u z hu hE]
  unfold nativeOrderedParentLabel
  rw [Equiv.symm_apply_apply]
  exact congrArg (componentEquiv l.group (κ ∘ ι) gi gs gd hf β)
    (nativeCoarsenVertex_of_point l.group F E _ _)

/-- A fine downstairs chamber lies over the declared native parent iff
it has a lifted representative wholly in that actual coarse chamber. -/
theorem original_native_parent_label_iff (c : Fin (Q).components) (x : DownstairsVertex Γ b) :
    parent (N x) = c ↔ ∃ v : Vertex Γ b, componentRegion Γ b v ⊆ componentRegion Γ a (U c) ∧
      downstairsComponent Γ b v = x := by
  constructor
  · intro h
    obtain ⟨v,hv⟩ := downstairsComponent_surjective Γ b x
    obtain ⟨z,hz⟩ := componentRegion_nonempty Γ b v
    let hOpen := actualNativeNestedOpen R l κ ι
    let u : Vertex Γ a := ConnectedComponents.mk (⟨z,hOpen hz.1⟩ : CutPoint Γ a)
    have hu : z ∈ componentRegion Γ a u := ⟨_,rfl⟩
    have hvu : componentRegion Γ b v ⊆ componentRegion Γ a u := by
      rw [componentRegion_eq_componentIn Γ b v ⟨z,hz.1⟩ hz.2,
        componentRegion_eq_componentIn Γ a u ⟨z,hu.1⟩ hu.2]
      exact connectedComponentIn_mono z hOpen
    obtain ⟨j,g,hj⟩ := exists_original_native_regluing_vertex_orbit R l P (κ ∘ ι) gi gs gd hf u
    have hj' : downstairsComponent Γ a (U j) = downstairsComponent Γ a u :=
      (Classical.downstairs_component_orbit Γ a (nativeReferencePSLAxes_simple Γ l (κ ∘ ι) gs gd)
        (U j) u).mpr ⟨g,hj.symm⟩
    have hJ : c = j := by
      rw [←h,←hv,original_native_nested_parent_at_point R l P κ hi hs hd hf ι v u z hz hu,
        ←hj',originalNativeNumberedDownstairsVertex_regluing]
    let w := componentAction Γ b g⁻¹ v
    have hw : downstairsComponent Γ b w = downstairsComponent Γ b v :=
      ((Classical.downstairs_component_orbit Γ b (nativeReferencePSLAxes_simple Γ l κ hs hd)
        v w).mpr ⟨g⁻¹,rfl⟩).symm
    refine ⟨w,?_,hw.trans hv⟩
    rw [hJ,show componentRegion Γ a (U j) = componentRegion Γ a (componentAction Γ a g⁻¹ u) by
      rw [hj]; exact congrArg (componentRegion Γ a) (inv_smul_smul g (U j)).symm]
    rw [componentRegion_move,componentRegion_move]
    exact image_mono hvu
  · rintro ⟨v,hv,rfl⟩
    obtain ⟨z,hz⟩ := componentRegion_nonempty Γ b v
    rw [original_native_nested_parent_at_point R l P κ hi hs hd hf ι v (U c) z hz (hv hz),
      originalNativeNumberedDownstairsVertex_regluing]

/-- Every actual relative fine vertex has a unique native ambient fine
label in the designated coarse fibre. -/
theorem exists_original_nested_numbered_vertex_equiv (c : Fin (Q).components) {q : ℕ}
    (d : Fin q → PSLAxis (componentSurface Γ a (U c)))
    (hLocal : IsSimpleCut (componentSurface Γ a (U c)) d)
    (hCut : ∀ z ∈ componentRegion Γ a (U c), z ∈ CutTree.cutOpen Γ b ↔
      z ∈ CutTree.cutOpen (componentSurface Γ a (U c)) d)
    (hMeet : ∀ u : Vertex (componentSurface Γ a (U c)) d,
      (componentRegion Γ a (U c) ∩ componentRegion (componentSurface Γ a (U c)) d u).Nonempty) :
    ∃ e : DownstairsVertex (componentSurface Γ a (U c)) d ≃ {v : Fin (D).components // parent v = c},
      ∀ (u : Vertex (componentSurface Γ a (U c)) d) (v : Vertex Γ b),
        componentRegion Γ b v = componentRegion Γ a (U c) ∩
          componentRegion (componentSurface Γ a (U c)) d u →
          (e (downstairsComponent (componentSurface Γ a (U c)) d u)).val = N (downstairsComponent Γ b v) := by
  obtain ⟨e,he⟩ := exists_original_nested_downstairs_vertex_equiv Γ a (U c) d b hLocal
    (nativeReferencePSLAxes_simple Γ l κ hs hd) (actualNativeNestedOpen R l κ ι) hCut hMeet
  let f : {x : DownstairsVertex Γ b // ∃ v : Vertex Γ b,
      componentRegion Γ b v ⊆ componentRegion Γ a (U c) ∧ downstairsComponent Γ b v = x} ≃
      {v : Fin (D).components // parent v = c} :=
    (N).subtypeEquiv (fun x => (original_native_parent_label_iff R l P κ hi hs hd hf ι c x).symm)
  refine ⟨e.trans f,fun u v hv => ?_⟩
  exact congrArg N (he u v hv)

end WP.V5.GenuineChildCut
