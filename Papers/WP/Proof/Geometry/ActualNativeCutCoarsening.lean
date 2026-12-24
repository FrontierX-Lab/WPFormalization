import Papers.WP.Proof.Topology.ActualFiniteCutSideCatalogEquivalence

/-! The original cusp and the original signed cuff survive on their actual
components when a finer multicurve is reglued. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups

namespace WP.Geometry.HyperbolicModel.FiniteCut.GlobalFactory

open Set PrimitiveAxisBridge MarkedCut Axial WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis

variable (Δ : Subgroup SL(2,ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  (F E : Finset (Classes.Primitive Δ)) (hEF : E ⊆ F)
include hEF

omit [DiscreteTopology Δ] [IsCancelSMul Δ ℍ] in
private theorem coarsening_cut_trace : cutTrace Δ E ⊆ cutTrace Δ F := by
  rintro p ⟨a,ha,hp⟩
  exact ⟨a,hEF ha,hp⟩

omit [DiscreteTopology Δ] [IsCancelSMul Δ ℍ] in
private theorem coarsening_complement : complement Δ F ⊆ complement Δ E :=
  compl_subset_compl.mpr (coarsening_cut_trace Δ F E hEF)

/-- This parent map uses the inclusion of the actual open complements. -/
def nativeCoarsenVertex : Components Δ F → Components Δ E :=
  (continuous_subtype_val.subtype_mk (fun p : complement Δ F =>
    coarsening_complement Δ F E hEF p.property)).connectedComponentsMap

omit [DiscreteTopology Δ] [IsCancelSMul Δ ℍ] in
theorem nativeCoarsenVertex_of_point (p : complement Δ F) :
    nativeCoarsenVertex Δ F E hEF (ConnectedComponents.mk p) =
      ConnectedComponents.mk (⟨p.val,coarsening_complement Δ F E hEF p.property⟩ : complement Δ E) :=
  Continuous.connectedComponentsMap_mk _ p

/-- The original *same* ambient parabolic class is carried into its actual
coarse vertex. Both choices of depth use a common deeper original cusp. -/
theorem native_coarsen_cuspVertex (c : ParabolicCuspClass Δ) :
    nativeCoarsenVertex Δ F E hEF (cuspVertex Δ F c) = cuspVertex Δ E c := by
  let d := min (ambientCuspDepth Δ F) (ambientCuspDepth Δ E)
  have hd : 0 < d := lt_min (ambientCuspDepth_pos Δ F) (ambientCuspDepth_pos Δ E)
  have hd4 : d ≤ 1/4 := (min_le_left _ _).trans (ambientCuspDepth_lt_quarter Δ F).le
  obtain ⟨p,hp⟩ := cuspRegion_nonempty Δ d hd hd4 _ (cuspClassPrimitive Δ c).property
  have hMem (K : Finset (Classes.Primitive Δ)) (hK : d ≤ ambientCuspDepth Δ K) :
      p ∈ cuspClassRegionAt Δ (ambientCuspDepth Δ K) c := by
    rw [cuspClassRegionAt_representative]
    obtain ⟨x,hx,rfl⟩ := hp
    exact ⟨x,lt_of_lt_of_le hx (mul_le_mul_of_nonneg_left hK (by norm_num)),rfl⟩
  have hpF := hMem F (min_le_left _ _)
  have hpE := hMem E (min_le_right _ _)
  let q : complement Δ F := ⟨p,ambient_cusp_avoids_cut Δ F c hpF⟩
  have hFine : ConnectedComponents.mk q = cuspVertex Δ F c :=
    (componentImage_iff Δ F _ q).mp (ambient_cusp_in_vertex Δ F c hpF)
  rw [←hFine,nativeCoarsenVertex_of_point]
  exact (componentImage_iff Δ E _ _).mp (ambient_cusp_in_vertex Δ E c hpE)

/-- A fine frontier lift of a retained cuff belongs to the coarse frontier
of the same signed side, with the same original lift and component centre. -/
theorem native_coarsen_retained_frontier
    (hs : ∀ c ∈ E, InjOn
      (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis) (Ico 0 (Classes.length Δ c)))
    (hd : ∀ c ∈ E, ∀ e ∈ E, c ≠ e → Disjoint (Classes.trace Δ c) (Classes.trace Δ e))
    (z : ℍ) (hz : z ∈ cutOpen Δ F) (c : Classes.Primitive Δ) (hc : c ∈ E) (γ : Δ)
    (hL : axisLift Δ c γ ⊆ frontier (pieceDomain Δ F z)) :
    ∃ hzE : z ∈ cutOpen Δ E,
      nativeCoarsenVertex Δ F E hEF (factoryVertex Δ F z hz) = factoryVertex Δ E z hzE ∧
      axisLift Δ c γ ⊆ frontier (pieceDomain Δ E z) := by
  have hOpen : cutOpen Δ F ⊆ cutOpen Δ E := by
    intro x hx he
    apply hx
    exact coarsening_cut_trace Δ F E hEF he
  have hzE : z ∈ cutOpen Δ E := hOpen hz
  refine ⟨hzE,nativeCoarsenVertex_of_point Δ F E hEF _,?_⟩
  have hComp : cutComponent Δ F z ⊆ cutComponent Δ E z :=
    isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_cutComponent Δ F z hz)
      (fun _ h => hOpen (cutComponent_subset Δ F z h))
  have hDom : pieceDomain Δ F z ⊆ pieceDomain Δ E z := closure_mono hComp
  obtain ⟨u,hu⟩ := range_nonempty (conjugateAxis (liftFrame Δ c γ))
  have huL : u ∈ axisLift Δ c γ := (axisLift_eq_normalized Δ c γ).symm ▸ hu
  have huD : u ∈ pieceDomain Δ E z := hDom ((pieceDomain_closed Δ F z).frontier_subset (hL huL))
  have huF : u ∈ frontier (pieceDomain Δ E z) := by
    apply (mem_frontier_iff_notMem_interior huD).mpr
    intro hI
    rw [pieceDomain_interior_eq_component Δ E z hzE] at hI
    apply cutComponent_subset Δ E z hI
    change OrbitSurface.projection Δ u ∈ cutTrace Δ E
    exact ⟨c,hc,(projection_axisLift Δ c γ) ▸ mem_image_of_mem _ huL⟩
  exact cut_lift_whole_frontier Δ E hs hd z hzE c hc γ u huL huF


/-- The parent of the exact fine incidence of a retained signed cuff is its
exact coarse incidence. The same physical orientation survives for every
cuff, even parallel cuffs and two incidences at the same vertex. -/
theorem native_coarsen_signed_cuff_vertex
    (hSF : ∀ c ∈ F, InjOn
      (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis) (Ico 0 (Classes.length Δ c)))
    (hDF : ∀ c ∈ F, ∀ e ∈ F, c ≠ e → Disjoint (Classes.trace Δ c) (Classes.trace Δ e))
    (c : Classes.Primitive Δ) (hc : c ∈ E) (b : Bool) :
    let hSE : ∀ c ∈ E, InjOn
      (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis) (Ico 0 (Classes.length Δ c)) :=
      fun c hc => hSF c (hEF hc)
    let hDE : ∀ c ∈ E, ∀ e ∈ E, c ≠ e → Disjoint (Classes.trace Δ c) (Classes.trace Δ e) :=
      fun c hc e he h => hDF c (hEF hc) e (hEF he) h
    nativeCoarsenVertex Δ F E hEF ((globalSideEquiv Δ F hSF hDF).symm (⟨c,hEF hc⟩,b)).1 =
      ((globalSideEquiv Δ E hSE hDE).symm (⟨c,hc⟩,b)).1 := by
  intro hSE hDE
  let f := (globalSideEquiv Δ F hSF hDF).symm (⟨c,hEF hc⟩,b)
  let e := (globalSideEquiv Δ E hSE hDE).symm (⟨c,hc⟩,b)
  let z := lift Δ F f.1
  let w := lift Δ E e.1
  have hz := lift_mem Δ F f.1
  have hw := lift_mem Δ E e.1
  let get (K : Finset (Classes.Primitive Δ))
      (hS : ∀ d ∈ K, InjOn
        (OrbitSurface.projection Δ ∘ (Classes.representative Δ d).axis) (Ico 0 (Classes.length Δ d)))
      (hD : ∀ d ∈ K, ∀ j ∈ K, d ≠ j → Disjoint (Classes.trace Δ d) (Classes.trace Δ j))
      (hcK : c ∈ K) := (globalSideEquiv Δ K hS hD).symm (⟨c,hcK⟩,b)
  have realized (K : Finset (Classes.Primitive Δ))
      (hS : ∀ d ∈ K, InjOn
        (OrbitSurface.projection Δ ∘ (Classes.representative Δ d).axis) (Ico 0 (Classes.length Δ d)))
      (hD : ∀ d ∈ K, ∀ j ∈ K, d ≠ j → Disjoint (Classes.trace Δ d) (Classes.trace Δ j))
      (hcK : c ∈ K) :
      ∃ γ : Δ, axisLift Δ c γ ⊆ frontier (pieceDomain Δ K (lift Δ K (get K hS hD hcK).1)) ∧
        cutLiftSide Δ (lift Δ K (get K hS hD hcK).1) c γ = b := by
    let s := get K hS hD hcK
    let u := lift Δ K s.1
    let t := boundaryComponentLift Δ K hS hD u (lift_mem Δ K s.1) s.2
    have ht : boundaryCutLiftComponent Δ K u t = s.2 :=
      boundaryComponentLift_spec Δ K hS hD u (lift_mem Δ K s.1) s.2
    have h := (catalog_signature Δ K hS hD u (lift_mem Δ K s.1) t).symm
    rw [ht] at h
    have hs : finiteCutSideEmbedding Δ K hS hD u (lift_mem Δ K s.1) s.2 = (⟨c,hcK⟩,b) :=
      (globalSideEquiv Δ K hS hD).apply_symm_apply _
    have hSig := h.trans hs
    have hClass : t.val.1.val = c := congrArg (fun a : K × Bool => a.1.val) hSig
    have hSide : cutLiftSide Δ u t.val.1.val t.val.2 = b := congrArg Prod.snd hSig
    exact ⟨t.val.2,hClass ▸ t.property,hClass ▸ hSide⟩
  obtain ⟨γ,hγ,hγside⟩ := realized F hSF hDF (hEF hc)
  obtain ⟨δ,hδ,hδside⟩ := realized E hSE hDE hc
  obtain ⟨hzE,hMap,hγE⟩ := native_coarsen_retained_frontier Δ F E hEF hSE hDE z hz c hc γ hγ
  have hcoarse : ambientComponentImage Δ E z = ambientComponentImage Δ E w :=
    same_side_ambient_image Δ E hSE hDE z w hzE hw c hc γ δ hγE hδ (hγside.trans hδside.symm)
  have hv (K : Finset (Classes.Primitive Δ)) (v : Components Δ K) :
      factoryVertex Δ K (lift Δ K v) (lift_mem Δ K v) = v := by
    apply (componentImage_iff Δ K v _).mp
    exact ⟨_,mem_cutComponent Δ K (lift Δ K v) (lift_mem Δ K v),rfl⟩
  have he : factoryVertex Δ E z hzE = e.1 := by
    apply (componentImage_iff Δ E e.1 _).mp
    change OrbitSurface.projection Δ z ∈ ambientComponentImage Δ E w
    rw [←hcoarse]
    exact ⟨z,mem_cutComponent Δ E z hzE,rfl⟩
  rw [hv F f.1] at hMap
  exact hMap.trans he

end WP.Geometry.HyperbolicModel.FiniteCut.GlobalFactory
