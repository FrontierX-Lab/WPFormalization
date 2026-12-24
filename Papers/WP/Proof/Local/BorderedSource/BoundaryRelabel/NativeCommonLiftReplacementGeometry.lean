import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualReplacementReferencePants
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualSharedReplacementWords

/-! Two true replacement axes with their common lift lie in the same
actual coarse chamber and give the exact whole complement comparison. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut ConvexDomain
open FiniteCut.OriginalBD FiniteCut.MarkedCut FiniteCut.GlobalFactory
open WP.Geometry.HyperbolicCusps

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
variable {n r k : ℕ} (κ : Fin r → Classes.Primitive Δ) (hi : Injective κ)
variable (hs : ∀ i, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ (κ i)).axis)
  (Ico 0 (Classes.length Δ (κ i))))
variable (hd : ∀ i j, i ≠ j → Disjoint (Classes.trace Δ (κ i)) (Classes.trace Δ (κ j)))
variable (hf : OrbitSurface.area Δ univ ≠ ⊤) (β : Fin n ≃ ParabolicCuspClass Δ) (ι : Fin k ↪ Fin r)

local notation "F" => orderedCut Δ κ
local notation "K" => orderedCut Δ (κ ∘ ι)
local notation "D" => cutData Δ κ hi hs hd hf β
local notation "η" => componentEquiv Δ (κ ∘ ι) (hi.comp ι.injective) (fun i => hs (ι i))
  (fun i j h => hd (ι i) (ι j) (ι.injective.ne h)) hf β
local notation "parent" => nativeOrderedParentLabel Δ κ hi hs hd hf β ι
local notation "W" e:max => componentImage Δ K ((η).symm (parent ((D).edgeVertex (e,0))))

omit [DiscreteTopology Δ] [IsCancelSMul Δ ℍ] in
private theorem original_ordered_complement_after_omitting_one
    (a : Fin r → Classes.Primitive Δ) (e : Fin r) (hOmit : ∀ j : Fin r, j ∉ range ι ↔ j = e) :
    complement Δ (orderedCut Δ a) = complement Δ (orderedCut Δ (a ∘ ι)) \ Classes.trace Δ (a e) := by
  classical
  ext p
  change p ∉ cutTrace Δ (orderedCut Δ a) ↔
    p ∉ cutTrace Δ (orderedCut Δ (a ∘ ι)) ∧ p ∉ Classes.trace Δ (a e)
  constructor
  · intro h
    refine ⟨?_,fun he => h ⟨a e,Finset.mem_image.mpr ⟨e,Finset.mem_univ _,rfl⟩,he⟩⟩
    rintro ⟨d,hd,hr⟩
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hd
    exact h ⟨a (ι i),Finset.mem_image.mpr ⟨ι i,Finset.mem_univ _,rfl⟩,hr⟩
  · rintro ⟨h,he⟩ ⟨c,hc,hp⟩
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hc
    by_cases hj : j = e
    · exact he (hj ▸ hp)
    · obtain ⟨i,rfl⟩ := not_not.mp (fun h => hj ((hOmit j).mp h))
      exact h ⟨a (ι i),Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩,hp⟩

/-- The exact common lift keeps the true new waist in the same native
coarse chamber, where its actual Jordan chart gives the whole cut comparison. -/
theorem original_native_replacement_geometry_of_common_lift
    (e : Fin r) (hOmit : ∀ j : Fin r, j ∉ range ι ↔ j = e)
    (κ' : Fin r → Classes.Primitive Δ) (hI : Injective κ')
    (hS : ∀ i, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ (κ' i)).axis)
      (Ico 0 (Classes.length Δ (κ' i))))
    (hD : ∀ i j, i ≠ j → Disjoint (Classes.trace Δ (κ' i)) (Classes.trace Δ (κ' j)))
    (hKeep : κ' ∘ ι = κ ∘ ι) (g : Δ)
    (hMeet : (axisLift Δ (κ e) 1 ∩ axisLift Δ (κ' e) g).Nonempty)
    (M : MarkedFourPunctureCuffPair
      (Subtype.val ⁻¹' Classes.trace Δ (κ e) : Set (W e))
      (Subtype.val ⁻¹' Classes.trace Δ (κ' e) : Set (W e))) :
    let F' := orderedCut Δ κ'
    let D' := cutData Δ κ' hI hS hD hf β
    let α' := componentEquiv Δ κ' hI hS hD hf β
    Classes.trace Δ (κ' e) ⊆ W e ∧
      W e \ Classes.trace Δ (κ' e) =
        componentImage Δ F' (α'.symm (D'.edgeVertex (e,0))) ∪
        componentImage Δ F' (α'.symm (D'.edgeVertex (e,1))) ∧
      Nonempty (↥(complement Δ F) ≃ₜ ↥(complement Δ F')) := by
  classical
  intro F' D' α'
  let c := (η).symm (parent ((D).edgeVertex (e,0)))
  let z := lift Δ K c
  have hz : z ∈ cutOpen Δ K := lift_mem Δ K c
  have hOld : Classes.trace Δ (κ e) ⊆ W e := by
    rw [native_ordered_single_cuff_chamber_decomposition Δ κ hi hs hd hf β ι e hOmit]
    exact subset_union_right
  have hNoCut : Classes.trace Δ (κ' e) ⊆ complement Δ K := by
    intro x hx he
    obtain ⟨u,hu,hX⟩ := he
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hu
    have he' : e ≠ ι j := fun h => (hOmit (ι j)).mpr h.symm (mem_range_self j)
    have hEq : κ' (ι j) = κ (ι j) := congrFun hKeep j
    have hXt : x ∈ Classes.trace Δ (κ' (ι j)) := by rw [hEq]; exact hX
    exact disjoint_left.mp (hD e (ι j) he') hx hXt
  obtain ⟨x,hX,hX'⟩ := hMeet
  have hxOld : OrbitSurface.projection Δ x ∈ W e :=
    hOld ((projection_axisLift Δ (κ e) 1) ▸ mem_image_of_mem _ hX)
  have hxNew : OrbitSurface.projection Δ x ∈ Classes.trace Δ (κ' e) :=
    (projection_axisLift Δ (κ' e) g) ▸ mem_image_of_mem _ hX'
  let X := (Subtype.val : complement Δ K → OrbitSurface Δ) ⁻¹' Classes.trace Δ (κ' e)
  have hXPre : IsPreconnected X := by
    apply IsInducing.subtypeVal.isPreconnected_image.mp
    rw [Subtype.image_preimage_coe,inter_eq_right.mpr hNoCut,Classes.trace]
    exact (isPreconnected_range (Classes.representative Δ (κ' e)).isometry.continuous).image _
      (OrbitSurface.continuous_projection Δ).continuousOn
  have hIn : Classes.trace Δ (κ' e) ⊆ W e := by
    intro p hp
    let x₀ : complement Δ K := ⟨OrbitSurface.projection Δ x,hNoCut hxNew⟩
    let p₀ : complement Δ K := ⟨p,hNoCut hp⟩
    have hxV : ConnectedComponents.mk x₀ = c := (componentImage_iff Δ K c x₀).mp hxOld
    have he := ConnectedComponents.coe_eq_coe'.mpr (hXPre.subset_connectedComponent (show x₀ ∈ X from hxNew) (show p₀ ∈ X from hp))
    exact (componentImage_iff Δ K c p₀).mpr (he.trans hxV)
  let K' := orderedCut Δ (κ' ∘ ι)
  have hK : K' = K := congrArg (orderedCut Δ) hKeep
  have hz' : z ∈ cutOpen Δ K' := hK.symm ▸ hz
  have hIn' : Classes.trace Δ (κ' e) ⊆ ambientComponentImage Δ K' z := by
    rw [hK]
    exact hIn
  have hW' : W e = componentImage Δ K'
      ((componentEquiv Δ (κ' ∘ ι) (hI.comp ι.injective) (fun j => hS (ι j))
        (fun j t h => hD (ι j) (ι t) (ι.injective.ne h)) hf β).symm
        (nativeOrderedParentLabel Δ κ' hI hS hD hf β ι (D'.edgeVertex (e,0)))) := by
    calc
      W e = ambientComponentImage Δ K' z := by rw [hK]; rfl
      _ = _ := ordered_cuff_coarse_chamber_eq_of_trace_sub Δ κ' hI hS hD hf β ι e hOmit z hz' hIn'
  have hNewParts : W e \ Classes.trace Δ (κ' e) =
      componentImage Δ F' (α'.symm (D'.edgeVertex (e,0))) ∪
        componentImage Δ F' (α'.symm (D'.edgeVertex (e,1))) := by
    rw [hW',native_ordered_single_cuff_chamber_decomposition Δ κ' hI hS hD hf β ι e hOmit]
    ext p
    constructor
    · rintro ⟨h | h,hNe⟩
      · exact h
      · exact (hNe h).elim
    · intro h
      refine ⟨Or.inl h,?_⟩
      intro he
      have hp : p ∈ complement Δ F' := by
        rcases h with h | h
        · exact ambient_image_subset Δ F' _ h
        · exact ambient_image_subset Δ F' _ h
      exact hp ⟨κ' e,Finset.mem_image.mpr ⟨e,Finset.mem_univ _,rfl⟩,he⟩
  obtain ⟨Q,hQ⟩ := M.exists_cuff_image_homeomorph
  have hEquiv := original_finer_complements_homeomorph_of_local_change
    (ambient_image_subset Δ K z) (relative_image_clopen Δ K z hz) hOld hIn Q hQ
  refine ⟨hIn,hNewParts,?_⟩
  change Nonempty (↥(complement Δ (orderedCut Δ κ)) ≃ₜ ↥(complement Δ (orderedCut Δ κ')))
  rw [original_ordered_complement_after_omitting_one Δ ι κ e hOmit,
    original_ordered_complement_after_omitting_one Δ ι κ' e hOmit,hKeep]
  exact hEquiv

#print axioms original_native_replacement_geometry_of_common_lift

end WP.V5.BoundaryRelabelProposal
