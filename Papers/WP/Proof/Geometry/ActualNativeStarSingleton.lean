import Papers.WP.Proof.Geometry.ActualNativeTwoCutSideGenus
import Papers.WP.Proof.RandomGeometry.GeneralPlanarStarCut

/-! Opening the other waist of an actual two-leaf planar star keeps the
whole retained leaf, including its original labelled cusp set and genus. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open Set
open scoped UpperHalfPlane MatrixGroups Classical BigOperators

namespace WP.Geometry.HyperbolicModel.FiniteCut.MarkedCut
open WP.External PrimitiveAxisBridge WP.Geometry.HyperbolicCusps
open WP.RandomGeometry WP.RandomGeometry.PlanarCut WP.V5.Stage1.CarrierCut

private theorem singleton_side_of_separating {n : ℕ} (D : MulticurveCutData n 1)
    (hConn : D.ConnectedWithin Finset.univ) (hSep : D.edgeVertex (0,0) ≠ D.edgeVertex (0,1))
    (b : Fin 2) :
    D.IsSide 0 {D.edgeVertex (0,b)} ∧ (D.internalEdges {D.edgeVertex (0,b)}).card = 0 := by
  let f (j : Fin 2) := D.edgeVertex (0,j)
  have hi : Function.Injective f := by
    intro i j h
    fin_cases i <;> fin_cases j
    · rfl
    · exact (hSep h).elim
    · exact (hSep h.symm).elim
    · rfl
  have hlo : 2 ≤ D.components := by simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f hi
  have hhi := connected_components_le D hConn
  have h2 : D.components = 2 := by omega
  have hsurj : Function.Surjective f := by
    let e := finCongr h2
    intro v
    obtain ⟨i,hi'⟩ := Finite.surjective_of_injective (f:=e ∘ f) (e.injective.comp hi) (e v)
    exact ⟨i,e.injective hi'⟩
  have hC : (Finset.univ : Finset (Fin D.components)) \ {f b} = {f b.rev} := by
    ext v
    obtain ⟨j,rfl⟩ := hsurj v
    simp only [Finset.mem_sdiff,Finset.mem_univ,true_and,Finset.mem_singleton,hi.eq_iff]
    fin_cases b <;> fin_cases j <;> decide
  have hc (v : Fin D.components) : D.ConnectedWithin {v} := by
    refine ⟨⟨v,Finset.mem_singleton_self v⟩,?_⟩
    intro a ha a' ha'
    rw [Finset.mem_singleton.mp ha,Finset.mem_singleton.mp ha']
  have hCross : D.crossingEdges {f b} = {0} := by
    ext e
    rw [Fin.eq_zero e]
    rw [MulticurveCutData.crossingEdges]
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    change Xor (f 0 ∈ {f b}) (f 1 ∈ {f b}) ↔ 0 ∈ ({0} : Finset (Fin 1))
    simp only [Finset.mem_singleton,hi.eq_iff]
    fin_cases b <;> decide
  have hZero : D.internalEdges {f b} = ∅ := by
    ext i
    rw [Fin.eq_zero i,internal_mem_iff]
    change (f 0 ∈ {f b} ∧ f 1 ∈ {f b}) ↔ _
    simp only [Finset.mem_singleton,hi.eq_iff,Finset.notMem_empty]
    fin_cases b <;> decide
  exact ⟨⟨⟨_,Finset.mem_singleton_self _⟩,by rw [hC]; simp,hCross,hc _,by rw [hC]; exact hc _⟩,
    by rw [hZero]; exact Finset.card_empty⟩

variable (Δ : Subgroup SL(2,ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  (κ : Fin 2 → Classes.Primitive Δ) (hi : Function.Injective κ)
  (hs : ∀ e, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ (κ e)).axis)
    (Ico 0 (Classes.length Δ (κ e))))
  (hd : ∀ i j, i ≠ j → Disjoint (Classes.trace Δ (κ i)) (Classes.trace Δ (κ j)))
  (hf : OrbitSurface.area Δ univ ≠ ⊤) {n : ℕ} (β : Fin n ≃ ParabolicCuspClass Δ)

local notation "K" i:max => κ ∘ keepOnlyIndex i
local notation "KI" i:max => hi.comp (keepOnlyIndex i).injective
local notation "KS" i:max => (fun e : Fin 1 => hs (keepOnlyIndex i e))
local notation "KD" i:max => (fun (a b : Fin 1) h => hd (keepOnlyIndex i a) (keepOnlyIndex i b)
  ((keepOnlyIndex i).injective.ne h))
local notation "D" => cutData Δ κ hi hs hd hf β
local notation "D₁" i:max => cutData Δ (K i) (KI i) (KS i) (KD i) hf β
local notation "p" i:max => nativeTwoCutParentLabel Δ κ hi hs hd hf β i
local notation "U" i:max b:max => nativeTwoCutSide Δ κ hi hs hd hf β i b

/-- A native, simultaneously cut two-leaf star recovers the original
same-parent planar side with all its own labels after retaining either
of its two physical waists. -/
theorem native_star_two_keep_only_planar_leaf {g : ℕ} (k : Fin 2 → ℕ)
    (f : PlanarLabelBlocks n 2 k) (I : (generalPlanarStarCut g n 2 k f).Isomorphism D)
    (i : Fin 2) : ∃ b : Fin 2,
      (D₁ i).genus ((D₁ i).edgeVertex (0,b)) = 0 ∧
      (D₁ i).IsSide 0 { (D₁ i).edgeVertex (0,b) } ∧
      (D₁ i).SideGenus { (D₁ i).edgeVertex (0,b) } 0 ∧
      (D₁ i).cuspSet { (D₁ i).edgeVertex (0,b) } = f.labelSet i := by
  let v (j : Fin 2) := I.vertexEquiv j.succ
  let q := I.vertexEquiv (0 : Fin 3)
  let b (j : Fin 2) := if I.flip j then (1:Fin 2).rev else 1
  let w (j : Fin 2) := if I.flip j then (0:Fin 2).rev else 0
  have hv (j : Fin 2) : (D).edgeVertex (j,b j) = v j := (I.edge_eq j 1).symm
  have hq (j : Fin 2) : (D).edgeVertex (j,w j) = q := (I.edge_eq j 0).symm
  have hSlots (j a : Fin 2) : (D).edgeVertex (j,a) = q ∨ (D).edgeVertex (j,a) = v j := by
    cases h : I.flip j <;> fin_cases a
    · exact .inl (by simpa [w,h] using hq j)
    · exact .inr (by simpa [b,h] using hv j)
    · exact .inr (by simpa [b,h] using hv j)
    · exact .inl (by simpa [w,h] using hq j)
  have hLeaf (j : Fin 2) : ∀ a : Fin 2, (D).edgeVertex (j.rev,a) ≠ v j := by
    have hne : j.rev ≠ j := by fin_cases j <;> decide
    have hnon : q ≠ v j := I.vertexEquiv.injective.ne (Fin.succ_ne_zero j).symm
    have hdiff : v j.rev ≠ v j :=
      (I.vertexEquiv.injective.comp (Fin.succ_injective _)).ne hne
    intro a h
    exact (hSlots j.rev a).elim (fun hr => hnon (hr.symm.trans h)) (fun hr => hdiff (hr.symm.trans h))
  have hSep (j : Fin 2) : (D₁ j).edgeVertex (0,0) ≠ (D₁ j).edgeVertex (0,1) := by
    have hVQ : (p j) (v j) ≠ (p j) q := by
      intro he
      rcases (nativeTwoCutParentLabel_eq_iff Δ κ hi hs hd hf β j (v j) q).mp he with he | ⟨⟨a,ha⟩,_⟩
      · exact (Fin.succ_ne_zero j) (I.vertexEquiv.injective he)
      · exact hLeaf j a ha
    have h := hVQ
    rw [←hv j,←hq j,nativeTwoCutParentLabel_side,nativeTwoCutParentLabel_side] at h
    cases z : I.flip j <;> simpa [b,w,z,ne_comm] using h
  have hU : U i (b i) = {v i} := by
    ext c
    rw [mem_nativeTwoCutSide,←nativeTwoCutParentLabel_side Δ κ hi hs hd hf β i (b i),hv i,
      nativeTwoCutParentLabel_eq_iff Δ κ hi hs hd hf β,Finset.mem_singleton]
    constructor
    · rintro (h | ⟨_,⟨a,ha⟩⟩)
      · exact h
      · exact (hLeaf i a ha).elim
    · exact Or.inl
  have hCut := nativeTwoCutSide_isSide Δ κ hi hs hd hf β hSep i (b i)
  have hCuts (j : Fin 2) : ∃ V, (D).IsSide j V :=
    ⟨_,nativeTwoCutSide_isSide Δ κ hi hs hd hf β hSep j (b j)⟩
  have hInternal := internal_card_add_one D (cut_connected Δ κ hi hs hd hf β) hCuts
    (U i (b i)) hCut.2.2.2.1
  rw [hU,Finset.card_singleton] at hInternal
  have h0 : ((D).internalEdges {v i}).card = 0 := by omega
  have hGen : (D).genus (v i) = 0 := (I.genus_eq i.succ).trans
    (by simp [generalPlanarStarCut,Fin.succ_ne_zero])
  have hg₁ := nativeTwoCutSide_genus Δ κ hi hs hd hf β hSep i (b i)
  rw [hU] at hg₁
  simp only [MulticurveCutData.SideGenus,Finset.sum_singleton,hGen,h0,Finset.card_singleton,
    zero_add] at hg₁
  have hgZero : (D₁ i).genus ((D₁ i).edgeVertex (0,b i)) = 0 := by omega
  have hLabels : (D).cuspSet {v i} = f.labelSet i := by
    ext j
    simp only [MulticurveCutData.cuspSet,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton,
      v,←I.cusp_eq,I.vertexEquiv.injective.eq_iff]
    exact (generalPlanarStarCut_cusp_leaf_iff g n 2 k f i j).trans (f.mem_labelSet i j).symm
  have hTrueLabels := nativeTwoCutSide_cuspSet Δ κ hi hs hd hf β i (b i)
  rw [hU,hLabels] at hTrueLabels
  obtain ⟨hS,hEmpty⟩ := singleton_side_of_separating (D₁ i)
    (cut_connected Δ (K i) (KI i) (KS i) (KD i) hf β) (hSep i) (b i)
  refine ⟨b i,hgZero,hS,?_,hTrueLabels.symm⟩
  simp [MulticurveCutData.SideGenus,hEmpty,hgZero]

end WP.Geometry.HyperbolicModel.FiniteCut.MarkedCut
