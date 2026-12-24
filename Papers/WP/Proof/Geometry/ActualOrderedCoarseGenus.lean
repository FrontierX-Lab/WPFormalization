import Papers.WP.Proof.Geometry.ActualCutCoarsenedSides
import Papers.WP.Proof.Geometry.ActualNativeTwoCutSideGenus
import Papers.WP.Proof.Geometry.ActualOrderedCutCuspTransport
import Papers.WP.Proof.External.MulticurveRestrictionGeometry

/-! Gluing any ordered subset of a simultaneous cut. The actual coarse
chamber's genus is computed using the fine chamber genera and the
removed physical cuffs. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical BigOperators ENNReal

namespace WP.Geometry.HyperbolicModel.FiniteCut.MarkedCut

open WP.External PrimitiveAxisBridge GlobalFactory WP.Geometry.HyperbolicCusps
open WP.V5.Stage1.CarrierCut

variable (Δ : Subgroup SL(2,ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  {n r k : ℕ} (f : Fin r → Classes.Primitive Δ) (hi : Function.Injective f)
  (hs : ∀ i, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ (f i)).axis)
    (Ico 0 (Classes.length Δ (f i))))
  (hd : ∀ i j, i ≠ j → Disjoint (Classes.trace Δ (f i)) (Classes.trace Δ (f j)))
  (hf : OrbitSurface.area Δ univ ≠ ⊤) (β : Fin n ≃ ParabolicCuspClass Δ)
  (ι : Fin k ↪ Fin r)

local notation "F" => orderedCut Δ f
local notation "E" => orderedCut Δ (f ∘ ι)
local notation "gi" => hi.comp ι.injective
local notation "gs" => fun i : Fin k => hs (ι i)
local notation "gd" => fun (i j : Fin k) h => hd (ι i) (ι j) (ι.injective.ne h)
local notation "C" => cutData Δ f hi hs hd hf β
local notation "D" => cutData Δ (f ∘ ι) gi gs gd hf β
local notation "α" => componentEquiv Δ f hi hs hd hf β
local notation "η" => componentEquiv Δ (f ∘ ι) gi gs gd hf β

omit [DiscreteTopology Δ] [IsCancelSMul Δ ℍ] in
private theorem orderedCut_subset_of_embedding : E ⊆ F := by
  intro a ha
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
  exact Finset.mem_image.mpr ⟨ι i,Finset.mem_univ _,rfl⟩

/-- The numbered parent uses the actual inclusion of the open complements on
the one underlying quotient surface. -/
def nativeOrderedParentLabel (v : Fin (C).components) : Fin (D).components :=
  (η) (nativeCoarsenVertex Δ F E (orderedCut_subset_of_embedding Δ f ι) ((α).symm v))

local notation "parent" => nativeOrderedParentLabel Δ f hi hs hd hf β ι
local notation "fiber" w:max => (Finset.univ.filter fun v => parent v = w)

private theorem native_ordered_deleted_side_parent (i : Fin r) (h : i ∉ range ι) (b : Fin 2) :
    parent ((C).edgeVertex (i,b)) = parent ((C).edgeVertex (i,0)) := by
  have hNot : f i ∉ E := by
    intro hMem
    obtain ⟨a,_,ha⟩ := Finset.mem_image.mp hMem
    exact h ⟨a,hi ha⟩
  change (η) (nativeCoarsenVertex Δ F E _ ((α).symm ((α) (sideVertex Δ f hi hs hd (i,b))))) =
    (η) (nativeCoarsenVertex Δ F E _ ((α).symm ((α) (sideVertex Δ f hi hs hd (i,0)))))
  simp only [Equiv.symm_apply_apply]
  exact congrArg (η) (native_coarsen_removed_side_vertices Δ f hi hs hd E
    (orderedCut_subset_of_embedding Δ f ι) i hNot b 0)

private theorem native_ordered_fiber_area (w : Fin (D).components) :
    OrbitSurface.area Δ (componentImage Δ E ((η).symm w)) =
      ∑ v ∈ fiber w, OrbitSurface.area Δ (componentImage Δ F ((α).symm v)) := by
  let : Finite (Components Δ F) := Finite.of_equiv (Fin (C).components) (α).symm
  let p := nativeCoarsenVertex Δ F E (orderedCut_subset_of_embedding Δ f ι)
  let V := {x : Components Δ F // p x = (η).symm w}
  let Q : V ≃ ↥(fiber w) := (α).subtypeEquiv (by
    intro x
    change p x = _ ↔ _ ∈ fiber w
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,nativeOrderedParentLabel,
      Equiv.symm_apply_apply,p]
    exact (η).eq_symm_apply)
  calc
    _ = ∑' x : V, OrbitSurface.area Δ (componentImage Δ F x.val) :=
      native_coarse_chamber_area_eq_tsum Δ F E (orderedCut_subset_of_embedding Δ f ι) _
    _ = ∑' v : ↥(fiber w), OrbitSurface.area Δ (componentImage Δ F ((α).symm v.val)) := by
      have h := Q.tsum_eq (fun v : ↥(fiber w) => OrbitSurface.area Δ (componentImage Δ F ((α).symm v.val)))
      convert h using 1
      apply tsum_congr
      intro x
      rw [show (Q x).val = (α) x.val by rfl,Equiv.symm_apply_apply]
    _ = _ := by
      rw [tsum_fintype]
      exact Finset.sum_coe_sort (fiber w) (fun v => OrbitSurface.area Δ (componentImage Δ F ((α).symm v)))

private theorem native_ordered_fiber_boundaries (w : Fin (D).components) :
    (∑ v ∈ fiber w, (C).boundaryCount v) =
      (D).boundaryCount w +
        2*(Finset.univ.filter (fun i : Fin r => i ∉ range ι ∧ parent ((C).edgeVertex (i,0)) = w)).card := by
  let U := fiber w
  let S : Finset (Fin r × Fin 2) := Finset.univ.filter fun e => parent ((C).edgeVertex e) = w
  let I : Finset (Fin r) := Finset.univ.filter fun i => i ∉ range ι ∧ parent ((C).edgeVertex (i,0)) = w
  let j : Fin k × Fin 2 ↪ Fin r × Fin 2 := ι.prodMap (Function.Embedding.refl (Fin 2))
  have hCusp : (C).cuspSet U = Finset.univ.filter (fun i : Fin n => (D).cuspVertex i = w) := by
    ext i
    simp only [MulticurveCutData.cuspSet,Finset.mem_filter,Finset.mem_univ,true_and,U]
    rw [show parent ((C).cuspVertex i) = (D).cuspVertex i from
      native_ordered_cut_cusp_vertex_transport Δ f hi hs hd hf β ι i]
  have hKept : S.filter (fun e => e.1 ∈ range ι) =
      (Finset.univ.filter (fun e : Fin k × Fin 2 => (D).edgeVertex e = w)).map j := by
    ext e
    rcases e with ⟨i,b⟩
    simp only [S,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_map,mem_range]
    constructor
    · rintro ⟨h,⟨a,rfl⟩⟩
      refine ⟨(a,b),?_,rfl⟩
      exact (native_ordered_cut_retained_half_side_transport Δ f hi hs hd hf β ι a b).symm.trans h
    · rintro ⟨⟨a,b'⟩,he,heq⟩
      change (ι a,b') = (i,b) at heq
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj heq
      exact ⟨(native_ordered_cut_retained_half_side_transport Δ f hi hs hd hf β ι a b').trans he,⟨a,rfl⟩⟩
  have hDeleted : S.filter (fun e => e.1 ∉ range ι) = I ×ˢ (Finset.univ : Finset (Fin 2)) := by
    ext e
    simp only [S,I,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_product,and_true]
    by_cases he : e.1 ∈ range ι
    · simp only [he,not_true_eq_false,and_false,false_and]
    · rw [native_ordered_deleted_side_parent Δ f hi hs hd hf β ι e.1 he e.2]
      simp only [he,not_false_eq_true,and_true,true_and]
  have hSlots : carrierSlots (C) U = slotCount (D) w + 2*I.card := by
    have hAll : S.filter (fun e => e.1 ∈ range ι) ∪ S.filter (fun e => e.1 ∉ range ι) = S := by
      ext e
      simp only [Finset.mem_union,Finset.mem_filter]
      tauto
    have hDis : Disjoint (S.filter (fun e => e.1 ∈ range ι)) (S.filter (fun e => e.1 ∉ range ι)) := by
      refine Finset.disjoint_left.mpr fun e he₁ he₂ => ?_
      exact (Finset.mem_filter.mp he₂).2 (Finset.mem_filter.mp he₁).2
    have h := Finset.card_union_of_disjoint hDis
    rw [hAll,hKept,hDeleted,Finset.card_map,Finset.card_product,Finset.card_univ,Fintype.card_fin] at h
    have hS : Finset.univ.filter (fun e : Fin r × Fin 2 => (C).edgeVertex e ∈ U) = S := by
      ext e
      simp only [U,S,Finset.mem_filter,Finset.mem_univ,true_and]
    rw [carrierSlots,hS]
    change S.card = slotCount (D) w + I.card * 2 at h
    omega
  simp_rw [boundaryCount_eq]
  rw [Finset.sum_add_distrib,←selected_cusps_eq_sum,←carrierSlots_eq_sum,hCusp,hSlots]
  change cuspCount (D) w + (slotCount (D) w + 2*I.card) =
    (cuspCount (D) w + slotCount (D) w) + 2*I.card
  omega

/-- The actual genus and Euler relation for gluing any number of the
original physical cuffs, with loops counted once and both half-sides
removed from the boundary. -/
theorem native_ordered_coarse_chamber_genus (w : Fin (D).components) :
    (∑ v ∈ fiber w, (C).genus v) +
          (Finset.univ.filter (fun i : Fin r => i ∉ range ι ∧ parent ((C).edgeVertex (i,0)) = w)).card + 1 =
        (fiber w).card + (D).genus w := by
  have hArea := congrArg ENNReal.toReal (native_ordered_fiber_area Δ f hi hs hd hf β ι w)
  rw [ENNReal.toReal_sum (fun _ _ => ne_top_of_le_ne_top hf (measure_mono (subset_univ _)))] at hArea
  simp_rw [←Measure.real_def,native_cut_component_area_real] at hArea
  rw [←Finset.mul_sum] at hArea
  have hEq := mul_left_cancel₀ (show (2:ℝ)*Real.pi ≠ 0 by positivity) hArea
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,nsmul_eq_mul] at hEq
  simp only [←Nat.cast_sum] at hEq
  have hb := native_ordered_fiber_boundaries Δ f hi hs hd hf β ι w
  have hb' := congrArg (fun a : ℕ => (a:ℝ)) hb
  push_cast at hb'
  rw [←Nat.cast_sum] at hb'
  apply Nat.cast_injective (R:=ℝ)
  simp only [Nat.cast_add,Nat.cast_one]
  linarith only [hEq,hb']

/-- Physical coarse chambers identify precisely the vertices joined by
removing the omitted cuffs. The closed cover uses the same actual
frontiers on both sides of each deleted cuff. -/
theorem native_ordered_coarse_parent_eq_iff
    (a b : Fin (C).components) :
    parent a = parent b ↔
      Relation.ReflTransGen (fun x y => ∃ i : Fin r, i ∉ range ι ∧
        ∃ e e' : Fin 2, (C).edgeVertex (i,e) = x ∧ (C).edgeVertex (i,e') = y) a b := by
  let Step := fun x y => ∃ i : Fin r, i ∉ range ι ∧
    ∃ e e' : Fin 2, (C).edgeVertex (i,e) = x ∧ (C).edgeVertex (i,e') = y
  change parent a = parent b ↔ Relation.ReflTransGen Step a b
  have hStep {x y} (h : Step x y) : parent x = parent y := by
    obtain ⟨i,hiOmit,e,e',rfl,rfl⟩ := h
    exact (native_ordered_deleted_side_parent Δ f hi hs hd hf β ι i hiOmit e).trans
      (native_ordered_deleted_side_parent Δ f hi hs hd hf β ι i hiOmit e').symm
  refine ⟨?_,?_⟩
  · intro hab
    let w := (η).symm (parent a)
    let Z := componentImage Δ E w
    let V (v : Fin (C).components) := componentImage Δ F ((α).symm v)
    have hPre : IsPreconnected Z :=
      isPreconnected_connectedComponentIn.image _ (OrbitSurface.continuous_projection Δ).continuousOn
    have hFine (x : OrbitSurface Δ) (hx : x ∈ Z) : ∃ v, x ∈ closure (V v) := by
      by_cases h : x ∈ cutTrace Δ F
      · obtain ⟨c,hc,hx⟩ := h
        obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hc
        refine ⟨(α) (sideVertex Δ f hi hs hd (i,0)), ?_⟩
        simp only [V,Equiv.symm_apply_apply]
        exact frontier_subset_closure (trace_subset_frontier_side_vertex Δ f hi hs hd (i,0) hx)
      · let v := ConnectedComponents.mk (⟨x,h⟩ : complement Δ F)
        refine ⟨(α) v, subset_closure ?_⟩
        simp only [V,Equiv.symm_apply_apply]
        exact (componentImage_iff Δ F v ⟨x,h⟩).mpr rfl
    have hMeet {x : OrbitSurface Δ} {s t : Fin (C).components} (hx : x ∈ Z)
        (hsx : x ∈ closure (V s)) (htx : x ∈ closure (V t)) :
        s = t ∨ Step s t := by
      by_cases h : s = t
      · exact Or.inl h
      refine Or.inr ?_
      have hDis : Disjoint (V s) (V t) := componentImages_disjoint Δ F ((α).symm.injective.ne h)
      have hS : x ∉ V s := by
        intro hMem
        obtain ⟨y,hyS,hyT⟩ := mem_closure_iff_nhds.mp htx (V s)
          ((componentImage_open Δ F _).mem_nhds hMem)
        exact Set.disjoint_left.mp hDis hyS hyT
      have hT : x ∉ V t := by
        intro hMem
        obtain ⟨y,hyT,hyS⟩ := mem_closure_iff_nhds.mp hsx (V t)
          ((componentImage_open Δ F _).mem_nhds hMem)
        exact Set.disjoint_left.mp hDis hyS hyT
      have hsFront : x ∈ frontier (V s) := ⟨hsx,fun h => hS (interior_subset h)⟩
      have htFront : x ∈ frontier (V t) := ⟨htx,fun h => hT (interior_subset h)⟩
      obtain ⟨⟨i,c⟩,hiSide,hiTrace⟩ := mem_frontier_componentImage_exists_side_vertex Δ f hi hs hd _ hsFront
      obtain ⟨⟨j,d⟩,hjSide,hjTrace⟩ := mem_frontier_componentImage_exists_side_vertex Δ f hi hs hd _ htFront
      have hIndex : i = j := by
        by_contra h
        exact Set.disjoint_left.mp (hd i j h) hiTrace hjTrace
      subst j
      have hOmit : i ∉ range ι := by
        rintro ⟨j,rfl⟩
        apply ambient_image_subset Δ E _ hx
        exact ⟨f (ι j),Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩,hiTrace⟩
      refine ⟨i,hOmit,c,d,?_ ,?_⟩
      · exact (α).eq_symm_apply.mp hiSide
      · exact (α).eq_symm_apply.mp hjSide
    let good := Finset.univ.filter (fun v => Relation.ReflTransGen Step a v)
    let bad := Finset.univ.filter (fun v => ¬Relation.ReflTransGen Step a v)
    let U := ⋃ v ∈ good, closure (V v)
    let B := ⋃ v ∈ bad, closure (V v)
    have hUC : IsClosed U := isClosed_biUnion_finset fun _ _ => isClosed_closure
    have hBC : IsClosed B := isClosed_biUnion_finset fun _ _ => isClosed_closure
    have hCover : Z ⊆ U ∪ B := by
      intro x hx
      obtain ⟨v,hv⟩ := hFine x hx
      by_cases h : Relation.ReflTransGen Step a v
      · exact Or.inl (mem_iUnion.mpr ⟨v,mem_iUnion.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,hv⟩⟩)
      · exact Or.inr (mem_iUnion.mpr ⟨v,mem_iUnion.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,hv⟩⟩)
    have hDis : Z ∩ (U ∩ B) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨s,hs₀⟩ := mem_iUnion.mp hx.2.1
      obtain ⟨hGood,hsx⟩ := mem_iUnion.mp hs₀
      obtain ⟨t,ht₀⟩ := mem_iUnion.mp hx.2.2
      obtain ⟨hBad,htx⟩ := mem_iUnion.mp ht₀
      have hReach := (Finset.mem_filter.mp hGood).2
      apply (Finset.mem_filter.mp hBad).2
      rcases hMeet hx.1 hsx htx with rfl | h
      · exact hReach
      · exact hReach.tail h
    have hSub (v : Fin (C).components) (hv : parent v = parent a) : V v ⊆ Z := by
      have hv' := (η).eq_symm_apply.mpr hv
      change nativeCoarsenVertex Δ F E (orderedCut_subset_of_embedding Δ f ι) ((α).symm v) = w at hv'
      change V v ⊆ componentImage Δ E w
      rw [←hv']
      exact native_coarse_chamber_contains_fine Δ F E (orderedCut_subset_of_embedding Δ f ι) ((α).symm v)
    have hPoint (v : Fin (C).components) : (V v).Nonempty :=
      ⟨_,⟨_,mem_cutComponent Δ F _ (lift_mem Δ F ((α).symm v)),rfl⟩⟩
    have hZU : Z ⊆ U := by
      rcases isPreconnected_iff_subset_of_disjoint_closed.mp hPre U B hUC hBC hCover hDis with h | h
      · exact h
      · exfalso
        obtain ⟨x,hx⟩ := hPoint a
        have hxZ := hSub a rfl hx
        have hxU : x ∈ U := mem_iUnion.mpr
          ⟨a,mem_iUnion.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,.refl⟩,subset_closure hx⟩⟩
        have hw : x ∈ Z ∩ (U ∩ B) := ⟨hxZ,hxU,h hxZ⟩
        rwa [hDis] at hw
    obtain ⟨x,hx⟩ := hPoint b
    have hxZ := hSub b hab.symm hx
    obtain ⟨s,hs₀⟩ := mem_iUnion.mp (hZU hxZ)
    obtain ⟨hGood,hsx⟩ := mem_iUnion.mp hs₀
    have hReach := (Finset.mem_filter.mp hGood).2
    rcases hMeet hxZ hsx (subset_closure hx) with rfl | h
    · exact hReach
    · exact hReach.tail h
  · intro h
    induction h with
    | refl => rfl
    | tail path step eqParent => exact eqParent.trans (hStep step)

/-- The actual native cut realizes every field of the ordinary gluing
structure. Cusps and signed sides use the same ambient marking and the
vertices are the actual coarse chambers. -/
def nativeOrderedCutGluing : (C).Gluing ι (D) := by
  refine
    { vertexMap := parent
      vertex_surjective := ?_
      flip := fun _ => false
      cusp_eq := ?_
      edge_eq := ?_
      deleted_same_vertex := ?_
      fiber_connected := ?_
      genus_euler := ?_ }
  · intro w
    obtain ⟨v,hv⟩ := native_coarsen_vertex_surjective Δ F E
      (orderedCut_subset_of_embedding Δ f ι) ((η).symm w)
    refine ⟨(α) v,?_⟩
    unfold nativeOrderedParentLabel
    rw [Equiv.symm_apply_apply,hv,Equiv.apply_symm_apply]
  · intro j
    exact (native_ordered_cut_cusp_vertex_transport Δ f hi hs hd hf β ι j).symm
  · intro i j
    exact (native_ordered_cut_retained_half_side_transport Δ f hi hs hd hf β ι i j).symm
  · intro i h
    exact (native_ordered_deleted_side_parent Δ f hi hs hd hf β ι i h 1).symm
  · intro a b h
    have hPath := (native_ordered_coarse_parent_eq_iff Δ f hi hs hd hf β ι a b).mp h
    clear h
    induction hPath with
    | refl => exact .refl
    | tail path step ih =>
      obtain ⟨i,hi,c,d,rfl,rfl⟩ := step
      fin_cases c <;> fin_cases d
      · exact ih
      · exact ih.tail ⟨i,hi,Or.inl ⟨rfl,rfl⟩⟩
      · exact ih.tail ⟨i,hi,Or.inr ⟨rfl,rfl⟩⟩
      · exact ih
  · intro w
    rw [Nat.add_comm ((D).genus w)]
    exact (native_ordered_coarse_chamber_genus Δ f hi hs hd hf β ι w).symm

private theorem native_ordered_single_deleted_parent_eq_iff
    (e : Fin r) (hOmit : ∀ j : Fin r, j ∉ range ι ↔ j = e)
    (x : Fin (C).components) :
    parent x = parent ((C).edgeVertex (e,0)) ↔
      x = (C).edgeVertex (e,0) ∨ x = (C).edgeVertex (e,1) := by
  have hO : e ∉ range ι := (hOmit e).mpr rfl
  constructor
  · intro h
    have hPath := (native_ordered_coarse_parent_eq_iff Δ f hi hs hd hf β ι _ x).mp h.symm
    clear h
    induction hPath with
    | refl => exact Or.inl rfl
    | tail _ hStep _ =>
      obtain ⟨j,hj,_b,b,_hx,hy⟩ := hStep
      have he : j = e := (hOmit j).mp hj
      subst j
      fin_cases b
      · exact Or.inl hy.symm
      · exact Or.inr hy.symm
  · rintro (rfl | rfl)
    · rfl
    · exact native_ordered_deleted_side_parent Δ f hi hs hd hf β ι e hO 1

/-- The actual coarse open component is the union of its two original
open sides and the whole removed cuff. All retained cuffs remain outside. -/
theorem native_ordered_single_cuff_chamber_decomposition
    (e : Fin r) (hOmit : ∀ j : Fin r, j ∉ range ι ↔ j = e) :
    let u := (C).edgeVertex (e,0)
    let v := (C).edgeVertex (e,1)
    let w := parent u
    componentImage Δ E ((η).symm w) =
      componentImage Δ F ((α).symm u) ∪ componentImage Δ F ((α).symm v) ∪
        Classes.trace Δ (f e) := by
  let u := (C).edgeVertex (e,0)
  let v := (C).edgeVertex (e,1)
  let w := parent u
  let K := componentImage Δ E ((η).symm w)
  let U (x : Fin (C).components) := componentImage Δ F ((α).symm x)
  have hParent := native_ordered_single_deleted_parent_eq_iff Δ f hi hs hd hf β ι e hOmit
  have hFine (x : Fin (C).components) : U x ⊆ componentImage Δ E ((η).symm (parent x)) := by
    change U x ⊆ componentImage Δ E ((η).symm ((η)
      (nativeCoarsenVertex Δ F E (orderedCut_subset_of_embedding Δ f ι) ((α).symm x))))
    rw [(η).symm_apply_apply]
    exact native_coarse_chamber_contains_fine Δ F E (orderedCut_subset_of_embedding Δ f ι) ((α).symm x)
  have hTraceNotCut : Classes.trace Δ (f e) ⊆ complement Δ E := by
    intro p hp
    rintro ⟨c,hc,hpC⟩
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hc
    have hNe : e ≠ ι j := fun h => ((hOmit e).mpr rfl) ⟨j,h.symm⟩
    exact Set.disjoint_left.mp (hd e (ι j) hNe) hp hpC
  have hTrace : Classes.trace Δ (f e) ⊆ K := by
    intro p hp
    have hFront := trace_subset_frontier_side_vertex Δ f hi hs hd (e,0) hp
    have hV : (α).symm u = sideVertex Δ f hi hs hd (e,0) := (α).symm_apply_apply _
    change p ∈ componentImage Δ E ((η).symm ((η)
      (nativeCoarsenVertex Δ F E (orderedCut_subset_of_embedding Δ f ι) ((α).symm u))))
    rw [(η).symm_apply_apply,hV]
    exact mem_coarse_chamber_of_closure Δ F E (orderedCut_subset_of_embedding Δ f ι) _
      (frontier_subset_closure hFront) (hTraceNotCut hp)
  have hVK : U v ⊆ K := by
    change U v ⊆ componentImage Δ E ((η).symm (parent u))
    rw [← (hParent v).mpr (Or.inr rfl)]
    exact hFine v
  change K = U u ∪ U v ∪ Classes.trace Δ (f e)
  refine Subset.antisymm ?_ (union_subset (union_subset (hFine u) hVK) hTrace)
  intro p hp
  by_cases h : p ∈ cutTrace Δ F
  · obtain ⟨c,hc,hpC⟩ := h
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hc
    have hJ : j ∉ range ι := by
      rintro ⟨i,rfl⟩
      exact (ambient_image_subset Δ E (lift Δ E ((η).symm w)) hp)
        ⟨f (ι i),Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩,hpC⟩
    exact Or.inr (((hOmit j).mp hJ) ▸ hpC)
  · let x := ConnectedComponents.mk (⟨p,h⟩ : complement Δ F)
    let q := (α) x
    have hpQ : p ∈ U q := by
      change p ∈ componentImage Δ F ((α).symm ((α) x))
      rw [(α).symm_apply_apply]
      exact (componentImage_iff Δ F x ⟨p,h⟩).mpr rfl
    have hqW : parent q = w := by
      by_contra hNe
      exact Set.disjoint_left.mp (componentImages_disjoint Δ E ((η).symm.injective.ne hNe))
        (hFine q hpQ) hp
    rcases (hParent q).mp hqW with hq | hq
    · rw [hq] at hpQ
      exact Or.inl (Or.inl hpQ)
    · rw [hq] at hpQ
      exact Or.inl (Or.inr hpQ)

/-- Opening one original geodesic with distinct trivalent pants on its
sides yields the genuine genus-zero four-ended coarse chamber. Its labels
come from those two child chambers, with the opened half-sides removed. -/
theorem native_ordered_single_cuff_four_ended_pants
    (e : Fin r) (hOmit : ∀ j : Fin r, j ∉ range ι ↔ j = e)
    (hNe : (C).edgeVertex (e,0) ≠ (C).edgeVertex (e,1))
    (hPants : ∀ a : Fin (C).components, (C).genus a = 0 ∧ (C).boundaryCount a = 3) :
    let u := (C).edgeVertex (e,0)
    let v := (C).edgeVertex (e,1)
    let w := parent u
    (D).genus w = 0 ∧ (D).boundaryCount w = 4 ∧
      (∀ j, (D).cuspVertex j = w ↔ (C).cuspVertex j = u ∨ (C).cuspVertex j = v) ∧
      ∀ j b, (D).edgeVertex (j,b) = w ↔
        (C).edgeVertex (ι j,b) = u ∨ (C).edgeVertex (ι j,b) = v := by
  let u := (C).edgeVertex (e,0)
  let v := (C).edgeVertex (e,1)
  let w := parent u
  have hParents (x) : parent x = w ↔ x = u ∨ x = v :=
    native_ordered_single_deleted_parent_eq_iff Δ f hi hs hd hf β ι e hOmit x
  have hFib : fiber w = {u,v} := by
    ext x
    simpa only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,Finset.mem_singleton]
      using hParents x
  have hDel : (Finset.univ.filter (fun j : Fin r =>
      j ∉ range ι ∧ parent ((C).edgeVertex (j,0)) = w)) = {e} := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton,hOmit]
    exact ⟨And.left, fun he => ⟨he,by rw [he]⟩⟩
  have hG := native_ordered_coarse_chamber_genus Δ f hi hs hd hf β ι w
  have hB := native_ordered_fiber_boundaries Δ f hi hs hd hf β ι w
  have hNot : u ∉ ({v} : Finset (Fin (C).components)) := by simpa only [Finset.mem_singleton] using hNe
  rw [hFib,hDel,Finset.sum_insert hNot,Finset.sum_singleton,Finset.card_insert_of_notMem hNot,
    Finset.card_singleton,Finset.card_singleton,(hPants u).1,(hPants v).1] at hG
  rw [hFib,hDel,Finset.sum_insert hNot,Finset.sum_singleton,Finset.card_singleton,
    (hPants u).2,(hPants v).2] at hB
  change 2 = 2 + (D).genus w at hG
  change 6 = (D).boundaryCount w + 2 at hB
  have hGenus : (D).genus w = 0 := by omega
  have hBoundary : (D).boundaryCount w = 4 := by omega
  refine ⟨hGenus,hBoundary,fun j => ?_,fun j b => ?_⟩
  · exact congrArg (fun x => x = w)
      (native_ordered_cut_cusp_vertex_transport Δ f hi hs hd hf β ι j) ▸ hParents _
  · exact congrArg (fun x => x = w)
      (native_ordered_cut_retained_half_side_transport Δ f hi hs hd hf β ι j b) ▸ hParents _

/-- Rejoining the two half-sides of one loop cuff in a trivalent pair of
pants gives the actual once-ended torus. The remaining end has its original
cusp or half-side label. -/
theorem native_ordered_single_cuff_once_ended_torus
    (e : Fin r) (hOmit : ∀ j : Fin r, j ∉ range ι ↔ j = e)
    (hLoop : (C).edgeVertex (e,0) = (C).edgeVertex (e,1))
    (hPants : (C).genus ((C).edgeVertex (e,0)) = 0 ∧
      (C).boundaryCount ((C).edgeVertex (e,0)) = 3) :
    let u := (C).edgeVertex (e,0)
    let w := parent u
    (D).genus w = 1 ∧ (D).boundaryCount w = 1 ∧
      (∀ j, (D).cuspVertex j = w ↔ (C).cuspVertex j = u) ∧
      ∀ j b, (D).edgeVertex (j,b) = w ↔ (C).edgeVertex (ι j,b) = u := by
  let u := (C).edgeVertex (e,0)
  let w := parent u
  have hParents (x) : parent x = w ↔ x = u := by
    simpa only [← hLoop, or_self] using
      native_ordered_single_deleted_parent_eq_iff Δ f hi hs hd hf β ι e hOmit x
  have hFib : fiber w = {u} := by
    ext x
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      using hParents x
  have hDel : (Finset.univ.filter (fun j : Fin r =>
      j ∉ range ι ∧ parent ((C).edgeVertex (j,0)) = w)) = {e} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hOmit]
    exact ⟨And.left, fun he => ⟨he, by rw [he]⟩⟩
  have hG := native_ordered_coarse_chamber_genus Δ f hi hs hd hf β ι w
  have hB := native_ordered_fiber_boundaries Δ f hi hs hd hf β ι w
  rw [hFib, hDel, Finset.sum_singleton, Finset.card_singleton, Finset.card_singleton,
    hPants.1] at hG
  rw [hFib, hDel, Finset.sum_singleton, Finset.card_singleton, hPants.2] at hB
  change 2 = 1 + (D).genus w at hG
  change 3 = (D).boundaryCount w + 2 at hB
  have hGenus : (D).genus w = 1 := by omega
  have hBoundary : (D).boundaryCount w = 1 := by omega
  refine ⟨hGenus, hBoundary, fun j => ?_, fun j b => ?_⟩
  · exact congrArg (fun x => x = w)
      (native_ordered_cut_cusp_vertex_transport Δ f hi hs hd hf β ι j) ▸ hParents _
  · exact congrArg (fun x => x = w)
      (native_ordered_cut_retained_half_side_transport Δ f hi hs hd hf β ι j b) ▸ hParents _

#print axioms native_ordered_single_cuff_chamber_decomposition
#print axioms native_ordered_single_cuff_four_ended_pants

end WP.Geometry.HyperbolicModel.FiniteCut.MarkedCut
