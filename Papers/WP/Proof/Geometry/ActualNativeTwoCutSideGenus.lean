import Papers.WP.Proof.Geometry.ActualNativeTwoCutSide

/-! The genus of the physical coarse side is recovered from the exact
same-area chamber sum and its original cusp and boundary slots. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical BigOperators ENNReal

namespace WP.Geometry.HyperbolicModel.FiniteCut.MarkedCut

open WP.External PrimitiveAxisBridge GlobalFactory WP.Geometry.HyperbolicCusps
open WP.RandomGeometry.PlanarCut WP.V5.Stage1.CarrierCut RegionCompletion

private theorem carrierSlots_eq_crossing_and_internal {n r : ℕ}
    (D : MulticurveCutData n r) (U : Finset (Fin D.components)) :
    carrierSlots D U = (D.crossingEdges U).card+2*(D.internalEdges U).card := by
  simp only [carrierSlots,MulticurveCutData.crossingEdges,MulticurveCutData.internalEdges,
    Finset.card_eq_sum_ones,Finset.sum_filter,Fintype.sum_prod_type,Fin.sum_univ_two]
  rw [Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h₀ : D.edgeVertex (i,0) ∈ U <;> by_cases h₁ : D.edgeVertex (i,1) ∈ U <;>
    simp [h₀,h₁,Xor]

section NativeArea

variable (Δ : Subgroup SL(2,ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  {r : ℕ} (κ : Fin r → Classes.Primitive Δ) (hi : Function.Injective κ)
  (hs : ∀ e, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ (κ e)).axis)
    (Ico 0 (Classes.length Δ (κ e))))
  (hd : ∀ i j, i ≠ j → Disjoint (Classes.trace Δ (κ i)) (Classes.trace Δ (κ j)))
  (hf : OrbitSurface.area Δ univ ≠ ⊤) {n : ℕ} (β : Fin n ≃ ParabolicCuspClass Δ)
local notation "F" => orderedCut Δ κ
local notation "D" => cutData Δ κ hi hs hd hf β
local notation "α" => componentEquiv Δ κ hi hs hd hf β

/-- The actual numbered open component, with all its original
cusp slots and literal geodesic half-sides, has its Gauss--Bonnet area. -/
theorem native_cut_component_area_real (a : Fin (D).components) :
    (OrbitSurface.area Δ).real (componentImage Δ F ((α).symm a)) =
      2*Real.pi*(2*((D).genus a:ℝ)+((D).boundaryCount a:ℝ)-2) := by
  let w := (α).symm a
  let Q := pieceAt Δ κ hi hs hd hf β a
  have hArea : OrbitSurface.area Δ (componentImage Δ F w) = Q.model.surface.area univ :=
    canonical_area_interior Δ F (lift Δ F w) (lift_mem Δ F w)
  have hCount : (D).boundaryCount a = Q.model.cusps+Q.model.boundaries := by
    have h := (Fintype.card_congr
      (Equiv.sumCongr (cuspEquiv Δ κ hi hs hd hf β a)
        (halfSideEquiv Δ κ hi hs hd hf β a))).symm
    simpa only [MulticurveCutData.boundaryCount,MulticurveCutData.Boundary,
      Fintype.card_sum,Fintype.card_fin] using h
  have hg : Q.model.genus = (D).genus a := pieceAt_genus Δ κ hi hs hd hf β a
  have hEuler : (Q.model.negativeEuler:ℝ)+2 = 2*(Q.model.genus:ℝ)+
      (Q.model.cusps:ℝ)+(Q.model.boundaries:ℝ) := by exact_mod_cast Q.model.euler_eq
  have hn : ((D).boundaryCount a:ℝ) = (Q.model.cusps:ℝ)+(Q.model.boundaries:ℝ) := by exact_mod_cast hCount
  rw [hg] at hEuler
  change (OrbitSurface.area Δ (componentImage Δ F w)).toReal = _
  rw [hArea,Q.model.gauss_bonnet,ENNReal.toReal_ofReal (by positivity)]
  apply congrArg (fun x : ℝ => 2*Real.pi*x)
  linarith only [hEuler,hn]

end NativeArea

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

private theorem nativeTwoCutSide_area_sum (i b : Fin 2) :
    OrbitSurface.area Δ (componentImage Δ (E i) ((α₁ i).symm ((D₁ i).edgeVertex (0,b)))) =
      ∑ v ∈ U i b, OrbitSurface.area Δ (componentImage Δ F ((α).symm v)) := by
  let c := (D₁ i).edgeVertex (0,b)
  let w := (α₁ i).symm c
  let V := {a : Components Δ F // nativeTwoCutParent Δ κ i a = w}
  let R : V ≃ ↥(U i b) := (α).subtypeEquiv (by
    intro x
    rw [mem_nativeTwoCutSide,nativeTwoCutParentLabel,Equiv.symm_apply_apply]
    exact (α₁ i).eq_symm_apply)
  calc
    _ = ∑' a : V, OrbitSurface.area Δ (componentImage Δ F a.val) :=
      nativeTwoCutParent_area Δ κ hs hd hf i w
    _ = ∑' v : ↥(U i b), OrbitSurface.area Δ (componentImage Δ F ((α).symm v.val)) := by
      have hr := R.tsum_eq (fun v : ↥(U i b) => OrbitSurface.area Δ (componentImage Δ F ((α).symm v.val)))
      convert hr using 1
      apply tsum_congr
      intro a
      rw [show ((R a).val) = (α) a.val from rfl,Equiv.symm_apply_apply]
    _ = _ := by
      rw [tsum_fintype]
      exact Finset.sum_coe_sort (U i b) (fun v => OrbitSurface.area Δ (componentImage Δ F ((α).symm v)))

private theorem nativeTwoCutSide_boundaries
    (hSep : ∀ i : Fin 2, (D₁ i).edgeVertex (0,0) ≠ (D₁ i).edgeVertex (0,1))
    (i b : Fin 2) :
    (∑ v ∈ U i b, (D).boundaryCount v) =
      (D₁ i).boundaryCount ((D₁ i).edgeVertex (0,b)) + 2*((D).internalEdges (U i b)).card := by
  let c := (D₁ i).edgeVertex (0,b)
  have hUnique (e : Fin 1 × Fin 2) : (D₁ i).edgeVertex e = c ↔ e = (0,b) := by
    rcases e with ⟨j,a⟩
    rw [Fin.eq_zero j]
    constructor
    · intro h
      have h' : a = b := by
        fin_cases a <;> fin_cases b
        · rfl
        · exact (hSep i h).elim
        · exact (hSep i h.symm).elim
        · rfl
      rw [h']
    · rintro he
      rw [he]
  have hSlots : slotCount (D₁ i) c = 1 := by
    have he : (Finset.univ.filter fun e : Fin 1 × Fin 2 => (D₁ i).edgeVertex e = c) = {(0,b)} := by
      ext e
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton,hUnique]
    simp only [slotCount,he,Finset.card_singleton]
  have hCusp : ((D).cuspSet (U i b)).card = cuspCount (D₁ i) c := by
    simpa only [MulticurveCutData.cuspSet,Finset.mem_singleton,cuspCount,c] using
      congrArg Finset.card (nativeTwoCutSide_cuspSet Δ κ hi hs hd hf β i b)
  have hSide := nativeTwoCutSide_isSide Δ κ hi hs hd hf β hSep i b
  have hCross : ((D).crossingEdges (U i b)).card = 1 := by rw [hSide.2.2.1,Finset.card_singleton]
  rw [boundaryCount_eq (D₁ i),hSlots,←hCusp,selected_cusps_eq_sum]
  simp_rw [boundaryCount_eq D]
  rw [Finset.sum_add_distrib,←carrierSlots_eq_sum,carrierSlots_eq_crossing_and_internal,hCross]
  omega

/-- The actual planar singleton chamber gives the genuine planar side
of the simultaneous two-waist cut, with all original cusp labels. -/
theorem nativeTwoCutSide_genus
    (hSep : ∀ i : Fin 2, (D₁ i).edgeVertex (0,0) ≠ (D₁ i).edgeVertex (0,1))
    (i b : Fin 2) : (D).SideGenus (U i b) ((D₁ i).genus ((D₁ i).edgeVertex (0,b))) := by
  let c := (D₁ i).edgeVertex (0,b)
  have hArea := congrArg ENNReal.toReal (nativeTwoCutSide_area_sum Δ κ hi hs hd hf β i b)
  rw [ENNReal.toReal_sum (fun _ _ => ne_top_of_le_ne_top hf (measure_mono (subset_univ _)))] at hArea
  simp_rw [←Measure.real_def,native_cut_component_area_real] at hArea
  rw [←Finset.mul_sum] at hArea
  have hEq := mul_left_cancel₀ (show (2:ℝ)*Real.pi ≠ 0 by positivity) hArea
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,nsmul_eq_mul] at hEq
  simp only [←Nat.cast_sum] at hEq
  have hBoundary := nativeTwoCutSide_boundaries Δ κ hi hs hd hf β hSep i b
  have hConn := cut_connected Δ κ hi hs hd hf β
  obtain ⟨_,hCuts⟩ := native_two_separating_waists_three_components Δ κ hi hs hd hf β hSep
  have hSide := nativeTwoCutSide_isSide Δ κ hi hs hd hf β hSep i b
  have hTree := internal_card_add_one D hConn hCuts (U i b) hSide.2.2.2.1
  have hTreeR : (((D).internalEdges (U i b)).card:ℝ)+1=(U i b).card := by exact_mod_cast hTree
  have hBdR : ((∑ v ∈ U i b, (D).boundaryCount v : ℕ):ℝ) =
      ((D₁ i).boundaryCount c:ℝ)+2*((D).internalEdges (U i b)).card := by exact_mod_cast hBoundary
  have hG : (∑ v ∈ U i b, (D).genus v) = (D₁ i).genus c := by
    have hG' : ((∑ v ∈ U i b, (D).genus v : ℕ):ℝ) = ((D₁ i).genus c:ℝ) := by
      linarith only [hEq,hBdR,hTreeR]
    exact_mod_cast hG'
  change (∑ v ∈ U i b, (D).genus v) + ((D).internalEdges (U i b)).card + 1 =
    (U i b).card + (D₁ i).genus c
  omega

end WP.Geometry.HyperbolicModel.FiniteCut.MarkedCut
