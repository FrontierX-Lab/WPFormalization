import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualReplacementArcShores
import Papers.WP.Proof.Topology.ActualFiniteCutOriginalMarkedData

/-! A genuine lifted replacement arc reads an element in the actual
stabilizer of the original open side it crosses. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

open Set Function _root_.Topology
open scoped UpperHalfPlane MatrixGroups Pointwise Topology

namespace WP.V5.BoundaryRelabelProposal

open WP.External.HyperbolicPacking
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut ConvexDomain FreeLoops
open FiniteCut.MarkedCut FiniteCut.GlobalFactory FiniteCut.RegionCompletion
open FiniteCut.OriginalBD FiniteCut.PhysicalCuspLabels WP.Geometry.HyperbolicCusps

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
variable {n r : ℕ} (κ : Fin r → Classes.Primitive Δ) (hi : Injective κ)
variable (hs : ∀ i, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ (κ i)).axis)
  (Ico 0 (Classes.length Δ (κ i))))
variable (hd : ∀ i j, i ≠ j → Disjoint (Classes.trace Δ (κ i)) (Classes.trace Δ (κ j)))
variable (hf : OrbitSurface.area Δ univ ≠ ⊤) (β : Fin n ≃ ParabolicCuspClass Δ)
local notation "F" => orderedCut Δ κ
local notation "hS" => orderedCut_simple Δ κ hs
local notation "hD" => orderedCut_disjoint Δ κ hd
local notation "D" => cutData Δ κ hi hs hd hf β
local notation "Slabel" => markedSideEquiv Δ κ hi hs hd
local notation "α" => componentEquiv Δ κ hi hs hd hf β
local notation "vAt" j:max => (D).edgeVertex j

private theorem finTwo_cases (b : Fin 2) : b = 0 ∨ b = 1 := by
  fin_cases b
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Two lifts of an original nonloop cuff on the same fine frontier
differ by the actual fine chamber stabilizer. -/
theorem original_nonloop_cuff_lifts_relative_deck_mem_piece
    (e : Fin r) (hNe : vAt (e,0) ≠ vAt (e,1))
    (z : ℍ) (hz : z ∈ cutOpen Δ F) (γ δ : Δ)
    (hγ : axisLift Δ (κ e) γ ⊆ frontier (pieceDomain Δ F z))
    (hδ : axisLift Δ (κ e) δ ⊆ frontier (pieceDomain Δ F z)) :
    δ*γ⁻¹ ∈ pieceStabilizer Δ F z := by
  let v := factoryVertex Δ F z hz
  let θ := factoryTransporter Δ F z hz
  let w := lift Δ F v
  let hw := lift_mem Δ F v
  have hU := factoryTransporter_spec Δ F z hz
  have hDom := translated_domain Δ F F z w θ hU
  have hFront := (Homeomorph.smul θ).image_frontier (pieceDomain Δ F z)
  change (fun p : ℍ => θ • p) '' frontier (pieceDomain Δ F z) =
    frontier ((fun p : ℍ => θ • p) '' pieceDomain Δ F z) at hFront
  rw [hDom] at hFront
  have hMove (b : Δ) (hb : axisLift Δ (κ e) b ⊆ frontier (pieceDomain Δ F z)) :
      axisLift Δ (κ e) (θ*b) ⊆ frontier (pieceDomain Δ F w) := by
    intro y hy
    obtain ⟨t,rfl⟩ := (mem_axisLift Δ (κ e) (θ*b) y).mp hy
    apply hFront.subset
    refine ⟨(b : SL(2, ℝ)) • (Classes.representative Δ (κ e)).axis t,
      hb ((mem_axisLift Δ (κ e) b _).mpr ⟨t,rfl⟩),?_⟩
    change (θ : SL(2, ℝ)) • ((b : SL(2, ℝ)) • (Classes.representative Δ (κ e)).axis t) =
      ((θ*b : Δ) : SL(2, ℝ)) • (Classes.representative Δ (κ e)).axis t
    rw [Subgroup.coe_mul,mul_smul]
  let c := orderedCutEquiv Δ κ hi e
  let i : BoundaryCutLift Δ F w := ⟨⟨c,θ*γ⟩,hMove γ hγ⟩
  let j : BoundaryCutLift Δ F w := ⟨⟨c,θ*δ⟩,hMove δ hδ⟩
  let a := Slabel ⟨v,boundaryCutLiftComponent Δ F w i⟩
  let b := Slabel ⟨v,boundaryCutLiftComponent Δ F w j⟩
  have hRead (d : Δ) (hL : axisLift Δ (κ e) d ⊆ frontier (pieceDomain Δ F w)) :
      Slabel ⟨v,boundaryCutLiftComponent Δ F w (⟨⟨c,d⟩,hL⟩ : BoundaryCutLift Δ F w)⟩ =
      (e,finTwoEquiv.symm (cutLiftSide Δ w (κ e) d)) := by
    change (Equiv.prodCongr (orderedCutEquiv Δ κ hi).symm finTwoEquiv.symm)
      (globalSideEquiv Δ F hS hD ⟨v,boundaryCutLiftComponent Δ F w ⟨⟨c,d⟩,hL⟩⟩) = _
    rw [globalSideEquiv_forward,catalog_signature Δ F hS hD w hw]
    change ((orderedCutEquiv Δ κ hi).symm c,finTwoEquiv.symm (cutLiftSide Δ w (κ e) d)) = _
    rw [show c = orderedCutEquiv Δ κ hi e from rfl,Equiv.symm_apply_apply]
  have hA : a = (e,finTwoEquiv.symm (cutLiftSide Δ w (κ e) (θ*γ))) := hRead _ _
  have hB : b = (e,finTwoEquiv.symm (cutLiftSide Δ w (κ e) (θ*δ))) := hRead _ _
  have hvA : sideVertex Δ κ hi hs hd a = v := by
    unfold sideVertex a
    rw [(Slabel).symm_apply_apply]
  have hvB : sideVertex Δ κ hi hs hd b = v := by
    unfold sideVertex b
    rw [(Slabel).symm_apply_apply]
  have hvAB : vAt a = vAt b := congrArg α (hvA.trans hvB.symm)
  have hBit (x y : Fin 2) (hxy : vAt (e,x) = vAt (e,y)) : x = y := by
    rcases finTwo_cases x with rfl | rfl <;> rcases finTwo_cases y with rfl | rfl
    · rfl
    · exact (hNe hxy).elim
    · exact (hNe hxy.symm).elim
    · rfl
  rw [hA,hB] at hvAB
  have hSign := finTwoEquiv.symm.injective (hBit _ _ hvAB)
  have hStab := cutLift_same_side_mem_pieceStabilizer Δ F hS hD w hw (κ e) c.property
    (θ*γ) (θ*δ) (hMove γ hγ) (hMove δ hδ) hSign
  have hStab' : ((θ*δ)*(θ*γ)⁻¹) • cutComponent Δ F w = cutComponent Δ F w := hStab
  have hU' : θ • cutComponent Δ F z = cutComponent Δ F w := hU
  change (δ*γ⁻¹) • cutComponent Δ F z = cutComponent Δ F z
  calc
    (δ*γ⁻¹) • cutComponent Δ F z =
        θ⁻¹ • (((θ*δ)*(θ*γ)⁻¹) • (θ • cutComponent Δ F z)) := by
      simp only [←mul_smul]
      congr 1
      group
    _ = cutComponent Δ F z := by rw [hU',hStab',←hU',inv_smul_smul]

/-- A lifted geodesic arc goes from the chosen lift of the old cuff onto
one of its true frontier copies. Its relative deck word belongs to the
fine component actually visited by the arc interior. -/
theorem original_replacement_arc_relative_deck_side_with_frontier
    (e : Fin r) (hNe : vAt (e,0) ≠ vAt (e,1))
    (a : PrimitiveAxis (DeckGroup Δ) univ) (b d : Δ)
    (s₀ s₁ t₀ t₁ : ℝ) (ht : t₀ ≠ t₁)
    (h₀ : (b : SL(2, ℝ)) • a.axis t₀ = (Classes.representative Δ (κ e)).axis s₀)
    (h₁ : (b : SL(2, ℝ)) • a.axis t₁ =
      (d : SL(2, ℝ)) • (Classes.representative Δ (κ e)).axis s₁)
    (hOpen : ∀ t ∈ uIoo t₀ t₁, (b : SL(2, ℝ)) • a.axis t ∈ cutOpen Δ F) :
    let z := (b : SL(2, ℝ)) • a.axis ((t₀+t₁)/2)
    z ∈ cutOpen Δ F ∧ axisLift Δ (κ e) 1 ⊆ frontier (pieceDomain Δ F z) ∧
      d ∈ pieceStabilizer Δ F z := by
  let N (t : ℝ) := (b : SL(2, ℝ)) • a.axis t
  let z := N ((t₀+t₁)/2)
  let lo := min t₀ t₁
  let up := max t₀ t₁
  have hlt : lo < up := min_lt_max.mpr ht
  have hMid : (t₀+t₁)/2 ∈ Ioo lo up := by
    have hSum : lo + up = t₀+t₁ := min_add_max t₀ t₁
    exact ⟨by linarith,by linarith⟩
  have hz : z ∈ cutOpen Δ F := hOpen _ hMid
  have hN : Continuous N := (continuous_const_smul (b : SL(2, ℝ))).comp a.isometry.continuous
  have hImg : N '' Ioo lo up ⊆ cutComponent Δ F z := by
    have hconn : IsPreconnected (N '' Ioo lo up) := isPreconnected_Ioo.image _ hN.continuousOn
    exact hconn.subset_connectedComponentIn ⟨_,hMid,rfl⟩ (by
      rintro _ ⟨t,ht',rfl⟩
      exact hOpen t ht')
  have hClos : N '' Icc lo up ⊆ pieceDomain Δ F z := by
    rw [← closure_Ioo hlt.ne]
    exact (image_closure_subset_closure_image hN).trans (closure_mono hImg)
  let c := orderedCutEquiv Δ κ hi e
  have hFront (x : ℍ) (d₀ : Δ) (hx : x ∈ pieceDomain Δ F z)
      (hLine : x ∈ axisLift Δ (κ e) d₀) :
      axisLift Δ (κ e) d₀ ⊆ frontier (pieceDomain Δ F z) := by
    have hCut : x ∈ upstairsCut Δ F := by
      refine ⟨κ e,c.property,?_⟩
      rw [← projection_axisLift Δ (κ e) d₀]
      exact ⟨x,hLine,rfl⟩
    have hF' : x ∈ frontier (pieceDomain Δ F z) := by
      rw [(pieceDomain_closed Δ F z).frontier_eq,pieceDomain_interior_eq_component Δ F z hz]
      exact ⟨hx,fun h => (cutComponent_subset Δ F z h) hCut⟩
    exact cut_lift_whole_frontier Δ F hS hD z hz (κ e) c.property d₀ x hLine hF'
  have hL₀ : N t₀ ∈ axisLift Δ (κ e) 1 := by
    apply (mem_axisLift Δ (κ e) 1 _).mpr
    refine ⟨s₀,?_⟩
    simpa only [Subgroup.coe_one,one_smul] using h₀.symm
  have hL₁ : N t₁ ∈ axisLift Δ (κ e) d := (mem_axisLift Δ (κ e) d _).mpr ⟨s₁,h₁.symm⟩
  have hA₀ := hFront _ 1 (hClos ⟨t₀,left_mem_uIcc,rfl⟩) hL₀
  have hA₁ := hFront _ d (hClos ⟨t₁,right_mem_uIcc,rfl⟩) hL₁
  refine ⟨hz,hA₀,?_⟩
  simpa only [inv_one,mul_one] using original_nonloop_cuff_lifts_relative_deck_mem_piece
    Δ κ hi hs hd hf β e hNe z hz 1 d hA₀ hA₁

/-- A lifted geodesic arc goes from the chosen lift of the old cuff onto
one of its true frontier copies. Its relative deck word belongs to the
fine component actually visited by the arc interior. -/
theorem original_replacement_arc_relative_deck_mem_same_side_unordered
    (e : Fin r) (hNe : vAt (e,0) ≠ vAt (e,1))
    (a : PrimitiveAxis (DeckGroup Δ) univ) (b d : Δ)
    (s₀ s₁ t₀ t₁ : ℝ) (ht : t₀ ≠ t₁)
    (h₀ : (b : SL(2, ℝ)) • a.axis t₀ = (Classes.representative Δ (κ e)).axis s₀)
    (h₁ : (b : SL(2, ℝ)) • a.axis t₁ =
      (d : SL(2, ℝ)) • (Classes.representative Δ (κ e)).axis s₁)
    (hOpen : ∀ t ∈ uIoo t₀ t₁, (b : SL(2, ℝ)) • a.axis t ∈ cutOpen Δ F) :
    d ∈ pieceStabilizer Δ F ((b : SL(2, ℝ)) • a.axis ((t₀+t₁)/2)) := by
  exact (original_replacement_arc_relative_deck_side_with_frontier Δ κ hi hs hd hf β
    e hNe a b d s₀ s₁ t₀ t₁ ht h₀ h₁ hOpen).2.2

/-- A lifted geodesic arc goes from the chosen lift of the old cuff onto
one of its true frontier copies. Its relative deck word belongs to the
fine component actually visited by the arc interior. -/
theorem original_replacement_arc_relative_deck_mem_same_side
    (e : Fin r) (hNe : vAt (e,0) ≠ vAt (e,1))
    (a : PrimitiveAxis (DeckGroup Δ) univ) (b d : Δ)
    (s₀ s₁ t₀ t₁ : ℝ) (ht : t₀ < t₁)
    (h₀ : (b : SL(2, ℝ)) • a.axis t₀ = (Classes.representative Δ (κ e)).axis s₀)
    (h₁ : (b : SL(2, ℝ)) • a.axis t₁ =
      (d : SL(2, ℝ)) • (Classes.representative Δ (κ e)).axis s₁)
    (hOpen : ∀ t ∈ Ioo t₀ t₁, (b : SL(2, ℝ)) • a.axis t ∈ cutOpen Δ F) :
    d ∈ pieceStabilizer Δ F ((b : SL(2, ℝ)) • a.axis ((t₀+t₁)/2)) := by
  apply original_replacement_arc_relative_deck_mem_same_side_unordered Δ κ hi hs hd hf β
    e hNe a b d s₀ s₁ t₀ t₁ ht.ne h₀ h₁
  simpa only [uIoo_of_le ht.le] using hOpen

open WP.External.ShortLoopStraighteningGeometry
open WP.V5.Local.ConformalWitness.RootedGeodesics (primitive_axis_mem_trace primitive_axis_periodic
  primitive_axis_injOn periodic_eq_iff)

variable {k : ℕ} (ι : Fin k ↪ Fin r)
local notation "K" => orderedCut Δ (κ ∘ ι)
local notation "η" => componentEquiv Δ (κ ∘ ι) (hi.comp ι.injective) (fun i => hs (ι i))
  (fun i j h => hd (ι i) (ι j) (ι.injective.ne h)) hf β
local notation "parent" => nativeOrderedParentLabel Δ κ hi hs hd hf β ι
local notation "W" e:max => componentImage Δ K ((η).symm (parent (vAt (e,0))))
local notation "π" => OrbitSurface.projection Δ

/-- For the actual primitive replacement with exactly its prescribed two
crossings, no point of the intervening arc is on any original fine cuff.
Its lifted arc therefore reads an element in the actual original side. -/
theorem actual_ordered_replacement_arc_fine_side_with_frontier
    (e : Fin r) (hOmit : ∀ j : Fin r, j ∉ range ι ↔ j = e)
    (hNe : vAt (e,0) ≠ vAt (e,1))
    (a : PrimitiveAxis (DeckGroup Δ) univ) (hSimple : (primitiveLoop Δ a).Simple)
    (hInside : (primitiveLoop Δ a).trace ⊆ W e)
    (b d : Δ) (s₀ s₁ t₀ t₁ : ℝ) (ht : t₀ ≠ t₁)
    (htP : max t₀ t₁ < min t₀ t₁+a.period)
    (h₀ : (b : SL(2, ℝ)) • a.axis t₀ = (Classes.representative Δ (κ e)).axis s₀)
    (h₁ : (b : SL(2, ℝ)) • a.axis t₁ =
      (d : SL(2, ℝ)) • (Classes.representative Δ (κ e)).axis s₁)
    (hTwo : (primitiveLoop Δ a).trace ∩ Classes.trace Δ (κ e) =
      {π ((Classes.representative Δ (κ e)).axis s₀),π ((Classes.representative Δ (κ e)).axis s₁)}) :
    let z := (b : SL(2, ℝ)) • a.axis ((t₀+t₁)/2)
    z ∈ cutOpen Δ F ∧ axisLift Δ (κ e) 1 ⊆ frontier (pieceDomain Δ F z) ∧
      d ∈ pieceStabilizer Δ F z := by
  classical
  let o := Classes.representative Δ (κ e)
  let P (u : ℝ) := π (a.axis u)
  have hT (u : ℝ) : π ((b : SL(2, ℝ)) • a.axis u) = P u :=
    OrbitSurface.projection_smul Δ b _
  have hP₀ : P t₀ = π (o.axis s₀) := (hT t₀).symm.trans (congrArg π h₀)
  have hP₁ : P t₁ = π (o.axis s₁) :=
    (hT t₁).symm.trans ((congrArg π h₁).trans (OrbitSurface.projection_smul Δ d _))
  have hPInj : InjOn P (Ico (min t₀ t₁) (min t₀ t₁+a.period)) := by
    intro x hx y hy he
    obtain ⟨m,hm⟩ := (periodic_eq_iff a.period_pos (primitive_axis_periodic Δ a)
      (primitive_axis_injOn Δ a hSimple) x y).mp he
    have hL : (-1 : ℝ) < (m : ℝ) := by
      apply (mul_lt_mul_iff_right₀ a.period_pos).mp
      linarith only [hx.1,hx.2,hy.1,hy.2,hm]
    have hR : (m : ℝ) < 1 := by
      apply (mul_lt_mul_iff_right₀ a.period_pos).mp
      linarith only [hx.1,hx.2,hy.1,hy.2,hm]
    have hm₀ : m = 0 := by
      have hl : -1 < m := by exact_mod_cast hL
      have hr : m < 1 := by exact_mod_cast hR
      omega
    simpa only [hm₀,Int.cast_zero,zero_mul,add_zero] using hm.symm
  apply original_replacement_arc_relative_deck_side_with_frontier Δ κ hi hs hd hf β e hNe
    a b d s₀ s₁ t₀ t₁ ht h₀ h₁
  intro t ht'
  have hMem : P t ∈ (primitiveLoop Δ a).trace := primitive_axis_mem_trace Δ a t
  have hW : P t ∈ W e := hInside hMem
  intro hF
  rcases hF with ⟨c,hc,hcP⟩
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hc
  change π ((b : SL(2, ℝ)) • a.axis t) ∈ Classes.trace Δ (κ j) at hcP
  rw [hT] at hcP
  by_cases hj : j = e
  · subst j
    have hMeet : P t ∈ (primitiveLoop Δ a).trace ∩ Classes.trace Δ (κ e) := ⟨hMem,hcP⟩
    rw [hTwo,←hP₀,←hP₁] at hMeet
    have hIt : t ∈ Ico (min t₀ t₁) (min t₀ t₁+a.period) := ⟨ht'.1.le,ht'.2.trans htP⟩
    have hI₀ : t₀ ∈ Ico (min t₀ t₁) (min t₀ t₁+a.period) :=
      ⟨min_le_left _ _,(le_max_left _ _).trans_lt htP⟩
    have hI₁ : t₁ ∈ Ico (min t₀ t₁) (min t₀ t₁+a.period) :=
      ⟨min_le_right _ _,(le_max_right _ _).trans_lt htP⟩
    rcases hMeet with he | he
    · exact left_notMem_uIoo ((hPInj hIt hI₀ he) ▸ ht')
    · exact right_notMem_uIoo ((hPInj hIt hI₁ he) ▸ ht')
  · obtain ⟨i,hi'⟩ : j ∈ range ι := by
      by_contra h
      exact hj ((hOmit j).mp h)
    have hAway := ambient_image_subset Δ K
      (lift Δ K ((η).symm (parent (vAt (e,0))))) hW
    exact hAway ⟨κ (ι i),Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩,hi'.symm ▸ hcP⟩

/-- For the actual primitive replacement with exactly its prescribed two
crossings, no point of the intervening arc is on any original fine cuff.
Its lifted arc therefore reads an element in the actual original side. -/
theorem actual_ordered_replacement_arc_deck_mem_fine_side_unordered
    (e : Fin r) (hOmit : ∀ j : Fin r, j ∉ range ι ↔ j = e)
    (hNe : vAt (e,0) ≠ vAt (e,1))
    (a : PrimitiveAxis (DeckGroup Δ) univ) (hSimple : (primitiveLoop Δ a).Simple)
    (hInside : (primitiveLoop Δ a).trace ⊆ W e)
    (b d : Δ) (s₀ s₁ t₀ t₁ : ℝ) (ht : t₀ ≠ t₁)
    (htP : max t₀ t₁ < min t₀ t₁+a.period)
    (h₀ : (b : SL(2, ℝ)) • a.axis t₀ = (Classes.representative Δ (κ e)).axis s₀)
    (h₁ : (b : SL(2, ℝ)) • a.axis t₁ =
      (d : SL(2, ℝ)) • (Classes.representative Δ (κ e)).axis s₁)
    (hTwo : (primitiveLoop Δ a).trace ∩ Classes.trace Δ (κ e) =
      {π ((Classes.representative Δ (κ e)).axis s₀),π ((Classes.representative Δ (κ e)).axis s₁)}) :
    d ∈ pieceStabilizer Δ F ((b : SL(2, ℝ)) • a.axis ((t₀+t₁)/2)) := by
  exact (actual_ordered_replacement_arc_fine_side_with_frontier Δ κ hi hs hd hf β ι e hOmit hNe
    a hSimple hInside b d s₀ s₁ t₀ t₁ ht htP h₀ h₁ hTwo).2.2

/-- For the actual primitive replacement with exactly its prescribed two
crossings, no point of the intervening arc is on any original fine cuff.
Its lifted arc therefore reads an element in the actual original side. -/
theorem actual_ordered_replacement_arc_deck_mem_fine_side
    (e : Fin r) (hOmit : ∀ j : Fin r, j ∉ range ι ↔ j = e)
    (hNe : vAt (e,0) ≠ vAt (e,1))
    (a : PrimitiveAxis (DeckGroup Δ) univ) (hSimple : (primitiveLoop Δ a).Simple)
    (hInside : (primitiveLoop Δ a).trace ⊆ W e)
    (b d : Δ) (s₀ s₁ t₀ t₁ : ℝ) (ht : t₀ < t₁) (htP : t₁ < t₀+a.period)
    (h₀ : (b : SL(2, ℝ)) • a.axis t₀ = (Classes.representative Δ (κ e)).axis s₀)
    (h₁ : (b : SL(2, ℝ)) • a.axis t₁ =
      (d : SL(2, ℝ)) • (Classes.representative Δ (κ e)).axis s₁)
    (hTwo : (primitiveLoop Δ a).trace ∩ Classes.trace Δ (κ e) =
      {π ((Classes.representative Δ (κ e)).axis s₀),π ((Classes.representative Δ (κ e)).axis s₁)}) :
    d ∈ pieceStabilizer Δ F ((b : SL(2, ℝ)) • a.axis ((t₀+t₁)/2)) := by
  apply actual_ordered_replacement_arc_deck_mem_fine_side_unordered Δ κ hi hs hd hf β ι e hOmit hNe
    a hSimple hInside b d s₀ s₁ t₀ t₁ ht.ne _ h₀ h₁ hTwo
  simpa only [min_eq_left ht.le,max_eq_right ht.le] using htP

#print axioms original_replacement_arc_relative_deck_side_with_frontier
#print axioms actual_ordered_replacement_arc_fine_side_with_frontier
#print axioms actual_ordered_replacement_arc_deck_mem_fine_side_unordered
#print axioms actual_ordered_replacement_arc_deck_mem_fine_side
#print axioms original_nonloop_cuff_lifts_relative_deck_mem_piece
#print axioms original_replacement_arc_relative_deck_mem_same_side_unordered
#print axioms original_replacement_arc_relative_deck_mem_same_side

end WP.V5.BoundaryRelabelProposal
