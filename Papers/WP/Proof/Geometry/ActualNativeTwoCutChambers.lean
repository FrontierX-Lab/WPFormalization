import Papers.WP.Proof.Geometry.ActualNativeTwoCutSideGenus
import Papers.WP.Proof.Spectral.Supercritical.RootLeafIsolation.Combinatorial

/-! The selected singleton chambers of two incomparable planar sides
are disjoint as actual open subsets of the common parent. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical BigOperators

namespace WP.Geometry.HyperbolicModel.FiniteCut.MarkedCut
open WP.External PrimitiveAxisBridge GlobalFactory WP.Geometry.HyperbolicCusps
open WP.RandomGeometry.PlanarCut WP.V5.Stage1.RootLeafIsolation

variable (Δ : Subgroup SL(2,ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  (κ : Fin 2 → Classes.Primitive Δ) (hi : Function.Injective κ)
  (hs : ∀ e, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ (κ e)).axis)
    (Ico 0 (Classes.length Δ (κ e))))
  (hd : ∀ i j, i ≠ j → Disjoint (Classes.trace Δ (κ i)) (Classes.trace Δ (κ j)))
  (hf : OrbitSurface.area Δ univ ≠ ⊤) {n : ℕ} (β : Fin n ≃ ParabolicCuspClass Δ)

local notation "F" => orderedCut Δ κ
local notation "K" i:max => κ ∘ keepOnlyIndex i
local notation "E" i:max => orderedCut Δ (K i)
local notation "KI" i:max => hi.comp (keepOnlyIndex i).injective
local notation "KS" i:max => (fun e : Fin 1 => hs (keepOnlyIndex i e))
local notation "KD" i:max => (fun (a b : Fin 1) h => hd (keepOnlyIndex i a) (keepOnlyIndex i b)
  ((keepOnlyIndex i).injective.ne h))
local notation "D" => cutData Δ κ hi hs hd hf β
local notation "D₁" i:max => cutData Δ (K i) (KI i) (KS i) (KD i) hf β
local notation "α" => componentEquiv Δ κ hi hs hd hf β
local notation "α₁" i:max => componentEquiv Δ (K i) (KI i) (KS i) (KD i) hf β
local notation "U" i:max b:max => nativeTwoCutSide Δ κ hi hs hd hf β i b

private theorem native_disjoint_sides_disjoint_chambers (b : Fin 2 → Fin 2)
    (hU : Disjoint (U 0 (b 0)) (U 1 (b 1))) :
    Disjoint
      (componentImage Δ (E 0) ((α₁ 0).symm ((D₁ 0).edgeVertex (0,b 0))))
      (componentImage Δ (E 1) ((α₁ 1).symm ((D₁ 1).edgeVertex (0,b 1)))) := by
  let W (i : Fin 2) := (α₁ i).symm ((D₁ i).edgeVertex (0,b i))
  let S (i : Fin 2) := componentImage Δ (E i) (W i)
  let V := S 0 ∩ S 1
  have ho : IsOpen V := (componentImage_open Δ (E 0) (W 0)).inter
    (componentImage_open Δ (E 1) (W 1))
  apply Set.disjoint_left.mpr
  intro x hx₀ hx₁
  have hp₀ := OrbitSurface.projection_surjective Δ
  have hOpen : IsOpen ((OrbitSurface.projection Δ) ⁻¹' V) :=
    ho.preimage (OrbitSurface.continuous_projection Δ)
  obtain ⟨y,hy⟩ := hp₀ x
  have hy' : y ∈ (OrbitSurface.projection Δ) ⁻¹' V := by
    change OrbitSurface.projection Δ y ∈ V
    exact hy ▸ ⟨hx₀,hx₁⟩
  have hPos := WP.V5.Stage1.CollisionCoreEscape.actual_open_projection_area_positive Δ
    ((OrbitSurface.projection Δ) ⁻¹' V) hOpen ⟨y,hy'⟩
  rw [image_preimage_eq V hp₀] at hPos
  have hNon : (V \ cutTrace Δ F).Nonempty := by
    by_contra h
    have hsub : V ⊆ cutTrace Δ F := fun p hp => by
      by_contra hNot
      exact h ⟨p,hp,hNot⟩
    exact hPos.ne' (measure_mono_null hsub (cutTrace_area_zero Δ F))
  obtain ⟨p,hp₀',hp₁'⟩ := hNon
  let q : complement Δ F := ⟨p,hp₁'⟩
  let v := ConnectedComponents.mk q
  have hV (i : Fin 2) : p ∈ S i := by
    fin_cases i
    · exact hp₀'.1
    · exact hp₀'.2
  have hm (i : Fin 2) : (α) v ∈ U i (b i) := by
    have hEF : (E i) ⊆ F := by
      intro c hc
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hc
      exact Finset.mem_image.mpr ⟨keepOnlyIndex i j,Finset.mem_univ _,rfl⟩
    have hQ : nativeTwoCutParent Δ κ i v = W i := by
      change nativeCoarsenVertex Δ F (E i) hEF (ConnectedComponents.mk q) = W i
      rw [nativeCoarsenVertex_of_point]
      exact (componentImage_iff Δ (E i) (W i) _).mp (hV i)
    apply (mem_nativeTwoCutSide Δ κ hi hs hd hf β i (b i) _).mpr
    unfold nativeTwoCutParentLabel
    rw [Equiv.symm_apply_apply,hQ]
    exact (α₁ i).apply_symm_apply _
  exact Finset.disjoint_left.mp hU (hm 0) (hm 1)

/-- For two actual separating waists, the planar interiors selected by the
incomparable labelled cusp sides are truly disjoint, even along seams
removed when one passes from the joint cut to the singleton cuts. -/
theorem native_two_cut_incomparable_planar_chambers_disjoint
    {g : ℕ} (hg : 1 ≤ g) (heuler : (∑ a : Fin (D).components, (D).genus a)+2+1 = g+(D).components)
    (hSep : ∀ i : Fin 2, (D₁ i).edgeVertex (0,0) ≠ (D₁ i).edgeVertex (0,1))
    (b : Fin 2 → Fin 2) (hPlanar : ∀ i, (D₁ i).genus ((D₁ i).edgeVertex (0,b i)) = 0)
    (hIncomp : ¬ ((D₁ 0).cuspSet { (D₁ 0).edgeVertex (0,b 0) } ⊂
        (D₁ 1).cuspSet { (D₁ 1).edgeVertex (0,b 1) } ∨
      (D₁ 1).cuspSet { (D₁ 1).edgeVertex (0,b 1) } ⊂
        (D₁ 0).cuspSet { (D₁ 0).edgeVertex (0,b 0) })) :
    Disjoint
      (componentImage Δ (E 0) ((α₁ 0).symm ((D₁ 0).edgeVertex (0,b 0))))
      (componentImage Δ (E 1) ((α₁ 1).symm ((D₁ 1).edgeVertex (0,b 1)))) := by
  let V (i : Fin 2) := U i (b i)
  have hConn := cut_connected Δ κ hi hs hd hf β
  have hS (i : Fin 2) : (D).IsSide i (V i) := nativeTwoCutSide_isSide Δ κ hi hs hd hf β hSep i (b i)
  have hG (i : Fin 2) : (D).SideGenus (V i) 0 := by
    have h := nativeTwoCutSide_genus Δ κ hi hs hd hf β hSep i (b i)
    rw [hPlanar i] at h
    exact h
  have hCusp (i : Fin 2) : (D).cuspSet (V i) = (D₁ i).cuspSet { (D₁ i).edgeVertex (0,b i) } :=
    nativeTwoCutSide_cuspSet Δ κ hi hs hd hf β i (b i)
  have hCuts (i : Fin 2) : ∃ V, (D).IsSide i V := ⟨V i,hS i⟩
  obtain ⟨root,hRoot,_⟩ := exists_unique_genus_root D hg hConn heuler
    (fun i => ⟨V i,hS i,hG i⟩)
  have hAway (i : Fin 2) : root ∉ V i :=
    root_not_mem_planar_side D hConn hCuts root (by omega) i (V i) (hS i) (hG i)
  have hOne (i : Fin 2) : (V i).card = 1 := by
    refine (root_leaf_of_no_nested_cusp_side D hConn V hS hG
      (cut_stable Δ κ hi hs hd hf β) root hAway i ?_).1
    intro j hji
    rw [hCusp i,hCusp j]
    fin_cases i <;> fin_cases j
    · exact (hji rfl).elim
    · exact fun h => hIncomp h.symm
    · exact hIncomp
    · exact (hji rfl).elim
  have hNe : V 0 ≠ V 1 := by
    intro he
    have he' : ({(0:Fin 2)} : Finset (Fin 2)) = {1} :=
      (hS 0).2.2.1.symm.trans ((congrArg ((D).crossingEdges) he).trans (hS 1).2.2.1)
    exact (by decide : (0:Fin 2) ≠ 1) (Finset.singleton_injective he')
  obtain ⟨a,ha⟩ := Finset.card_eq_one.mp (hOne 0)
  obtain ⟨c,hc⟩ := Finset.card_eq_one.mp (hOne 1)
  have hac : a ≠ c := fun h => hNe (ha.trans (h ▸ hc.symm))
  apply native_disjoint_sides_disjoint_chambers Δ κ hi hs hd hf β b
  change Disjoint (V 0) (V 1)
  rw [ha,hc,Finset.disjoint_singleton]
  exact hac


/-- A cusp shared by the two chosen singleton chambers identifies a
single fine open chamber contained in both of them. -/
theorem native_two_cut_chambers_overlap_of_shared_cusp (b : Fin 2 → Fin 2) (j : Fin n)
    (h : ∀ i : Fin 2, (D₁ i).cuspVertex j = (D₁ i).edgeVertex (0,b i)) :
    ¬ Disjoint
      (componentImage Δ (E 0) ((α₁ 0).symm ((D₁ 0).edgeVertex (0,b 0))))
      (componentImage Δ (E 1) ((α₁ 1).symm ((D₁ 1).edgeVertex (0,b 1)))) := by
  let v := GlobalFactory.cuspVertex Δ F (β j)
  let z := GlobalFactory.lift Δ F v
  let q := OrbitSurface.projection Δ z
  have hq : q ∈ componentImage Δ F v :=
    ⟨z,mem_cutComponent Δ F z (GlobalFactory.lift_mem Δ F v),rfl⟩
  have hSub (i : Fin 2) :
      q ∈ componentImage Δ (E i) ((α₁ i).symm ((D₁ i).edgeVertex (0,b i))) := by
    have hEF : E i ⊆ F := by
      intro c hc
      obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hc
      exact Finset.mem_image.mpr ⟨keepOnlyIndex i k,Finset.mem_univ _,rfl⟩
    have hP : nativeTwoCutParent Δ κ i v = (α₁ i).symm ((D₁ i).edgeVertex (0,b i)) :=
      (α₁ i).eq_symm_apply.mpr ((nativeTwoCutParent_cusp Δ κ hi hs hd hf β i j).trans (h i))
    rw [←hP]
    exact native_coarse_chamber_contains_fine Δ F (E i) hEF v hq
  exact fun hDis => Set.disjoint_left.mp hDis (hSub 0) (hSub 1)

end WP.Geometry.HyperbolicModel.FiniteCut.MarkedCut
