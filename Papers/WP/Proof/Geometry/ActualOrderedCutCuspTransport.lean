import Papers.WP.Proof.Geometry.ActualNativeCutCoarsening
import Papers.WP.Proof.Topology.ActualFiniteCutOriginalMarkedData

/-! Actual ordered cut restriction preserves original ambient cusp and cuff
labels, using the same geometric parent map for their native components. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups

namespace WP.Geometry.HyperbolicModel.FiniteCut.MarkedCut
open Set PrimitiveAxisBridge GlobalFactory WP.Geometry.HyperbolicCusps

/-- Formula for the physical cusp vertex in the actual ordered fine and coarse
cuts, with the same ambient class and the same original cusp-label `j`. -/
theorem native_ordered_cut_cusp_vertex_transport
    (Δ : Subgroup SL(2,ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
    {n r k : ℕ} (f : Fin r → Classes.Primitive Δ) (hi : Function.Injective f)
    (hs : ∀ i, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ (f i)).axis)
      (Ico 0 (Classes.length Δ (f i))))
    (hd : ∀ i j, i ≠ j → Disjoint (Classes.trace Δ (f i)) (Classes.trace Δ (f j)))
    (hf : OrbitSurface.area Δ univ ≠ ⊤) (β : Fin n ≃ ParabolicCuspClass Δ)
    (ι : Fin k ↪ Fin r) (j : Fin n) :
    let F := orderedCut Δ f
    let E := orderedCut Δ (f ∘ ι)
    let h : E ⊆ F := by
      classical
      intro a ha
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
      exact Finset.mem_image.mpr ⟨ι i,Finset.mem_univ _,rfl⟩
    let g := f ∘ ι
    let gI := hi.comp ι.injective
    let gS : ∀ i, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ (g i)).axis)
      (Ico 0 (Classes.length Δ (g i))) := fun i => hs (ι i)
    let gD : ∀ i j, i ≠ j → Disjoint (Classes.trace Δ (g i)) (Classes.trace Δ (g j)) :=
      fun i j hij => hd (ι i) (ι j) (ι.injective.ne hij)
    let C := cutData Δ f hi hs hd hf β
    let D := cutData Δ g gI gS gD hf β
    let iF := componentEquiv Δ f hi hs hd hf β
    let iE := componentEquiv Δ g gI gS gD hf β
    iE (nativeCoarsenVertex Δ F E h (iF.symm (C.cuspVertex j))) = D.cuspVertex j := by
  dsimp only
  change componentEquiv Δ (f ∘ ι) _ _ _ hf β
    (nativeCoarsenVertex Δ (orderedCut Δ f) (orderedCut Δ (f ∘ ι)) _
      ((componentEquiv Δ f hi hs hd hf β).symm
        (componentEquiv Δ f hi hs hd hf β (cuspVertex Δ (orderedCut Δ f) (β j))))) =
    componentEquiv Δ (f ∘ ι) _ _ _ hf β (cuspVertex Δ (orderedCut Δ (f ∘ ι)) (β j))
  rw [Equiv.symm_apply_apply,native_coarsen_cuspVertex]

/-- Both numbered half-sides retain their original physical oriented cuff under
ordered restriction, including parallel cuff labels and loop incidences. -/
theorem native_ordered_cut_retained_half_side_transport
    (Δ : Subgroup SL(2,ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
    {n r k : ℕ} (f : Fin r → Classes.Primitive Δ) (hi : Function.Injective f)
    (hs : ∀ i, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ (f i)).axis)
      (Ico 0 (Classes.length Δ (f i))))
    (hd : ∀ i j, i ≠ j → Disjoint (Classes.trace Δ (f i)) (Classes.trace Δ (f j)))
    (hf : OrbitSurface.area Δ univ ≠ ⊤) (β : Fin n ≃ ParabolicCuspClass Δ)
    (ι : Fin k ↪ Fin r) (i : Fin k) (j : Fin 2) :
    let F := orderedCut Δ f
    let E := orderedCut Δ (f ∘ ι)
    let h : E ⊆ F := by
      classical
      intro a ha
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
      exact Finset.mem_image.mpr ⟨ι i,Finset.mem_univ _,rfl⟩
    let g := f ∘ ι
    let gI := hi.comp ι.injective
    let gS : ∀ i, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ (g i)).axis)
      (Ico 0 (Classes.length Δ (g i))) := fun i => hs (ι i)
    let gD : ∀ i j, i ≠ j → Disjoint (Classes.trace Δ (g i)) (Classes.trace Δ (g j)) :=
      fun i j hij => hd (ι i) (ι j) (ι.injective.ne hij)
    let C := cutData Δ f hi hs hd hf β
    let D := cutData Δ g gI gS gD hf β
    let iF := componentEquiv Δ f hi hs hd hf β
    let iE := componentEquiv Δ g gI gS gD hf β
    iE (nativeCoarsenVertex Δ F E h (iF.symm (C.edgeVertex (ι i,j)))) = D.edgeVertex (i,j) := by
  dsimp only
  change componentEquiv Δ (f ∘ ι) _ _ _ hf β
    (nativeCoarsenVertex Δ (orderedCut Δ f) (orderedCut Δ (f ∘ ι)) _
      ((componentEquiv Δ f hi hs hd hf β).symm
        (componentEquiv Δ f hi hs hd hf β (sideVertex Δ f hi hs hd (ι i,j))))) =
    componentEquiv Δ (f ∘ ι) _ _ _ hf β (sideVertex Δ (f ∘ ι) _ _ _ (i,j))
  rw [Equiv.symm_apply_apply]
  apply congrArg (componentEquiv Δ (f ∘ ι) _ _ _ hf β)
  exact native_coarsen_signed_cuff_vertex Δ (orderedCut Δ f) (orderedCut Δ (f ∘ ι)) _
    (orderedCut_simple Δ f hs) (orderedCut_disjoint Δ f hd) (f (ι i))
    (orderedCutEquiv Δ (f ∘ ι) (hi.comp ι.injective) i).property (finTwoEquiv j)

end WP.Geometry.HyperbolicModel.FiniteCut.MarkedCut
