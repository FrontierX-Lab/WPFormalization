import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.NativeCommonLiftReplacementGeometry

/-! The old and replacement fine cuts glue to the same actual ordered
coarse cut, and the replaced waist belongs to the specified coarse chamber. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

open Set Function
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

local notation "D" => cutData Δ κ hi hs hd hf β
local notation "T" κ:max => orderedCut Δ κ

/-- Given a fixed literal coarse tuple, the actual new waist is deleted
at exactly the coarse vertex containing its whole projected trace. -/
theorem original_native_replacement_gluing_to_fixed_coarse
    (μ : Fin k → Classes.Primitive Δ) (hI : Injective μ)
    (hS : ∀ i, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ (μ i)).axis)
      (Ico 0 (Classes.length Δ (μ i))))
    (hD : ∀ i j, i ≠ j → Disjoint (Classes.trace Δ (μ i)) (Classes.trace Δ (μ j)))
    (hμ : μ = κ ∘ ι) (e : Fin r) (hOmit : ∀ j : Fin r, j ∉ range ι ↔ j = e)
    (v : Components Δ (T μ))
    (hIn : Classes.trace Δ (κ e) ⊆ componentImage Δ (T μ) v) :
    ∃ G : (D).Gluing ι (cutData Δ μ hI hS hD hf β),
      G.flip = (fun _ => false) ∧
      G.vertexMap ((D).edgeVertex (e,0)) = componentEquiv Δ μ hI hS hD hf β v := by
  subst μ
  let G := nativeOrderedCutGluing Δ κ hi hs hd hf β ι
  let η := componentEquiv Δ (κ ∘ ι) hI hS hD hf β
  let z := GlobalFactory.lift Δ (T (κ ∘ ι)) v
  have hz : z ∈ cutOpen Δ (T (κ ∘ ι)) := lift_mem Δ _ v
  have hImg : componentImage Δ (T (κ ∘ ι)) v =
      componentImage Δ (T (κ ∘ ι)) (η.symm (G.vertexMap ((D).edgeVertex (e,0)))) :=
    ordered_cuff_coarse_chamber_eq_of_trace_sub Δ κ hi hs hd hf β ι e hOmit z hz hIn
  have hv : v = η.symm (G.vertexMap ((D).edgeVertex (e,0))) := by
    by_contra hNe
    let p := OrbitSurface.projection Δ ((Classes.representative Δ (κ e)).axis 0)
    have hp : p ∈ componentImage Δ (T (κ ∘ ι)) v := hIn ⟨_,mem_range_self _,rfl⟩
    exact (Set.disjoint_left.mp (componentImages_disjoint Δ (T (κ ∘ ι)) hNe)) hp (hImg ▸ hp)
  refine ⟨G,rfl,?_⟩
  rw [hv,Equiv.apply_symm_apply]

#print axioms original_native_replacement_gluing_to_fixed_coarse

end WP.V5.BoundaryRelabelProposal
