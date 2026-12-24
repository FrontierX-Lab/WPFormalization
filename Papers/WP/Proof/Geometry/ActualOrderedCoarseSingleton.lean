import Papers.WP.Proof.Geometry.ActualOrderedCoarseGenus
import Papers.WP.Proof.RandomGeometry.PrimitiveOneEdgeClassification

/-! The two sides of an original physical waist are recovered from any
simultaneous native cut, with their genera and original cusp labels. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical BigOperators ENNReal

namespace WP.Geometry.HyperbolicModel.FiniteCut.MarkedCut

open WP.External PrimitiveAxisBridge WP.Geometry.HyperbolicCusps WP.RandomGeometry
open WP.V5.Stage1.CarrierCut

variable (Δ : Subgroup SL(2,ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  {n r : ℕ} (f : Fin r → Classes.Primitive Δ) (hi : Function.Injective f)
  (hs : ∀ i, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ (f i)).axis)
    (Ico 0 (Classes.length Δ (f i))))
  (hd : ∀ i j, i ≠ j → Disjoint (Classes.trace Δ (f i)) (Classes.trace Δ (f j)))
  (hf : OrbitSurface.area Δ univ ≠ ⊤) (β : Fin n ≃ ParabolicCuspClass Δ)
  (i : Fin r)

local notation "ι" => keepOnlyIndex i
local notation "g" => f ∘ ι
local notation "gi" => hi.comp (keepOnlyIndex i).injective
local notation "gs" => fun j : Fin 1 => hs (ι j)
local notation "gd" => fun (j k : Fin 1) h => hd (ι j) (ι k) ((keepOnlyIndex i).injective.ne h)
local notation "C" => cutData Δ f hi hs hd hf β
local notation "D" => cutData Δ g gi gs gd hf β
local notation "p" => nativeOrderedParentLabel Δ f hi hs hd hf β ι
local notation "U" w:max => (Finset.univ.filter fun v => p v = w)

private theorem retained_half_side_parent (b : Fin 2) :
    p ((C).edgeVertex (i,b)) = (D).edgeVertex (0,b) :=
  native_ordered_cut_retained_half_side_transport Δ f hi hs hd hf β ι 0 b

private theorem omitted_waist_parent_eq (j : Fin r) (h : j ≠ i) :
    p ((C).edgeVertex (j,0)) = p ((C).edgeVertex (j,1)) := by
  apply (native_ordered_coarse_parent_eq_iff Δ f hi hs hd hf β ι _ _).mpr
  exact .single ⟨j,fun ⟨t,e⟩ => h e.symm,0,1,rfl,rfl⟩

private theorem singleton_fibre_connected (w : Fin (D).components) :
    (C).ConnectedWithin (U w) := by
  have hc := cut_connected Δ g gi gs gd hf β
  have hNon : (U w).Nonempty := by
    rcases OneEdgeCut.vertex_endpoints (D) hc w with h | h
    · exact ⟨(C).edgeVertex (i,0),by
        simpa only [Finset.mem_filter,Finset.mem_univ,true_and,
          retained_half_side_parent Δ f hi hs hd hf β i] using h.symm⟩
    · exact ⟨(C).edgeVertex (i,1),by
        simpa only [Finset.mem_filter,Finset.mem_univ,true_and,
          retained_half_side_parent Δ f hi hs hd hf β i] using h.symm⟩
  refine ⟨hNon,?_⟩
  intro x hx y hy
  have hxy : p x = p y := (Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm
  have hPath := (native_ordered_coarse_parent_eq_iff Δ f hi hs hd hf β ι x y).mp hxy
  clear hy hxy
  have hPath' : Relation.ReflTransGen ((C).AdjacentWithin (U w)) x y ∧ y ∈ U w := by
    induction hPath with
    | refl => exact ⟨.refl,hx⟩
    | tail hPath hStep ih =>
        obtain ⟨hGot,hFrom⟩ := ih
        have hEq := (native_ordered_coarse_parent_eq_iff Δ f hi hs hd hf β ι _ _).mpr (.single hStep)
        have hTo : _ ∈ U w := Finset.mem_filter.mpr
          ⟨Finset.mem_univ _,hEq.symm.trans (Finset.mem_filter.mp hFrom).2⟩
        obtain ⟨e,he,a,b,ha,hb⟩ := hStep
        rw [←ha] at hFrom hGot
        rw [←hb] at hTo ⊢
        refine ⟨?_,hTo⟩
        fin_cases a <;> fin_cases b
        · exact hGot
        · exact hGot.tail ⟨hFrom,hTo,e,Or.inl ⟨rfl,rfl⟩⟩
        · exact hGot.tail ⟨hFrom,hTo,e,Or.inr ⟨rfl,rfl⟩⟩
        · exact hGot
  exact hPath'.1

/-- The physical side of a retained separating waist induces the exact
side of any simultaneous fine cut. The equality of the two cusp sets
uses the same marked ambient parabolic classes. -/
theorem native_singleton_side_pullback
    (hSep : (D).edgeVertex (0,0) ≠ (D).edgeVertex (0,1)) (b : Fin 2) :
    let w := (D).edgeVertex (0,b)
    (C).IsSide i (U w) ∧
      (C).SideGenus (U w) ((D).genus w) ∧
      (C).cuspSet (U w) = (D).cuspSet {w} := by
  intro w
  let w' := (D).edgeVertex (0,b.rev)
  have hne : w ≠ w' := by
    fin_cases b
    · exact hSep
    · exact hSep.symm
  have hConn := cut_connected Δ g gi gs gd hf β
  have hComplement : (Finset.univ : Finset (Fin (C).components)) \ U w = U w' := by
    ext v
    simp only [Finset.mem_sdiff,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · intro h
      rcases OneEdgeCut.vertex_endpoints (D) hConn (p v) with h₀ | h₁
      · fin_cases b
        · exact (h h₀).elim
        · exact h₀
      · fin_cases b
        · exact h₁
        · exact (h h₁).elim
    · intro hwv hww
      exact hne (hww.symm.trans hwv)
  have hWithin := singleton_fibre_connected Δ f hi hs hd hf β i w
  have hOutside := singleton_fibre_connected Δ f hi hs hd hf β i w'
  have hCross : (C).crossingEdges (U w) = {i} := by
    ext j
    simp only [MulticurveCutData.crossingEdges,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
    by_cases h : j = i
    · subst j
      simp only [retained_half_side_parent Δ f hi hs hd hf β i]
      fin_cases b
      · simp [w,hSep.symm]
      · simp [w,hSep]
    · rw [omitted_waist_parent_eq Δ f hi hs hd hf β i j h]
      simp [Xor,h]
  have hInternal : (C).internalEdges (U w) =
      Finset.univ.filter (fun j : Fin r => j ∉ range ι ∧ p ((C).edgeVertex (j,0)) = w) := by
    ext j
    simp only [MulticurveCutData.internalEdges,Finset.mem_filter,Finset.mem_univ,true_and]
    by_cases h : j = i
    · subst j
      have hRange : i ∈ range ι := ⟨0,rfl⟩
      simp only [hRange,not_true_eq_false,false_and,iff_false,
        retained_half_side_parent Δ f hi hs hd hf β i]
      rintro ⟨h₀,h₁⟩
      exact hSep (h₀.trans h₁.symm)
    · have hRange : j ∉ range ι := fun ⟨t,e⟩ => h e.symm
      rw [omitted_waist_parent_eq Δ f hi hs hd hf β i j h]
      simp [hRange]
  refine ⟨⟨hWithin.1,hComplement ▸ hOutside.1,hCross,hWithin,hComplement ▸ hOutside⟩,?_ ,?_⟩
  · unfold MulticurveCutData.SideGenus
    rw [hInternal]
    exact native_ordered_coarse_chamber_genus Δ f hi hs hd hf β ι w
  · ext j
    simp only [MulticurveCutData.cuspSet,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
    rw [show p ((C).cuspVertex j) = (D).cuspVertex j from
      native_ordered_cut_cusp_vertex_transport Δ f hi hs hd hf β ι j]

private theorem exists_sign_of_side {q t : ℕ} (E : MulticurveCutData q t)
    {j : Fin t} {V : Finset (Fin E.components)} (hV : E.IsSide j V) :
    ∃ a : Fin 2, E.edgeVertex (j,a) ∈ V ∧ E.edgeVertex (j,a.rev) ∉ V := by
  have h := PlanarCut.side_crossing E j V hV
  unfold Xor at h
  rcases h with ⟨h₀,h₁⟩ | ⟨h₁,h₀⟩
  · exact ⟨0,h₀,h₁⟩
  · exact ⟨1,h₁,h₀⟩

private theorem singleton_components_two
    (hSep : (D).edgeVertex (0,0) ≠ (D).edgeVertex (0,1)) : (D).components = 2 := by
  have hConn := cut_connected Δ g gi gs gd hf β
  rcases OneEdgeCut.components_one_or_two (D) hConn with h | h
  · exfalso
    apply hSep
    apply Fin.ext
    have h₀ := ((D).edgeVertex (0,0)).isLt
    have h₁ := ((D).edgeVertex (0,1)).isLt
    omega
  · exact h

/-- A genuine original waist and its original cusp set are planar
in an arbitrary simultaneous cut exactly when they are planar in the
physical one-waist cut of the same surface. -/
theorem native_singleton_planar_side_iff (S : Finset (Fin n)) :
    (C).PlanarSide i S ↔ (D).PlanarSide 0 S := by
  have hConn := cut_connected Δ g gi gs gd hf β
  constructor
  · rintro ⟨Y,hY,hG,hC⟩
    obtain ⟨b,hIn,hOut⟩ := exists_sign_of_side (C) hY
    let w := (D).edgeVertex (0,b)
    let w' := (D).edgeVertex (0,b.rev)
    have hSame {u v : Fin (C).components} (h : p u = p v) : u ∈ Y ↔ v ∈ Y := by
      have hPath := (native_ordered_coarse_parent_eq_iff Δ f hi hs hd hf β ι u v).mp h
      clear h
      induction hPath with
      | refl => rfl
      | tail path step ih =>
          apply ih.trans
          obtain ⟨j,hj,a,c,rfl,rfl⟩ := step
          have hNo : j ∉ (C).crossingEdges Y := by
            rw [hY.2.2.1,Finset.mem_singleton]
            rintro rfl
            exact hj ⟨0,rfl⟩
          have hEq : (C).edgeVertex (j,0) ∈ Y ↔ (C).edgeVertex (j,1) ∈ Y := by
            simp only [MulticurveCutData.crossingEdges,Finset.mem_filter,Finset.mem_univ,true_and,Xor] at hNo
            tauto
          fin_cases a <;> fin_cases c
          · rfl
          · exact hEq
          · exact hEq.symm
          · rfl
    have hP := retained_half_side_parent Δ f hi hs hd hf β i
    have hSep : (D).edgeVertex (0,0) ≠ (D).edgeVertex (0,1) := by
      intro h
      apply hOut
      refine (hSame ?_).mp hIn
      rw [hP,hP]
      fin_cases b
      · exact h
      · exact h.symm
    have hFibre : Y = U w := by
      ext v
      simp only [Finset.mem_filter,Finset.mem_univ,true_and]
      constructor
      · intro hv
        have hvP : p v = w ∨ p v = w' := by
          fin_cases b
          · exact OneEdgeCut.vertex_endpoints (D) hConn (p v)
          · exact (OneEdgeCut.vertex_endpoints (D) hConn (p v)).symm
        rcases hvP with h | h
        · exact h
        · exfalso
          apply hOut
          exact (hSame (h.trans (hP _).symm)).mp hv
      · intro h
        exact (hSame (h.trans (hP _).symm)).mpr hIn
    obtain ⟨_,hGenus,hLabels⟩ := native_singleton_side_pullback Δ f hi hs hd hf β i hSep b
    have hg : (D).genus w = 0 := by
      change (C).SideGenus (U w) ((D).genus w) at hGenus
      rw [hFibre] at hG
      unfold MulticurveCutData.SideGenus at hG hGenus
      omega
    rw [hFibre,hLabels] at hC
    rw [←hC]
    exact OneEdgeCut.genus_zero_planarSide (D) hConn
      (singleton_components_two Δ f hi hs hd hf β i hSep) w hg
  · rintro ⟨Y,hY,hG,hC⟩
    obtain ⟨b,hIn,hOut⟩ := exists_sign_of_side (D) hY
    let w := (D).edgeVertex (0,b)
    let w' := (D).edgeVertex (0,b.rev)
    have hSep : (D).edgeVertex (0,0) ≠ (D).edgeVertex (0,1) := by
      intro h
      apply hOut
      fin_cases b
      · exact h ▸ hIn
      · exact h ▸ hIn
    have hY' : Y = {w} := by
      ext v
      rw [Finset.mem_singleton]
      have hvP : v = w ∨ v = w' := by
        fin_cases b
        · exact OneEdgeCut.vertex_endpoints (D) hConn v
        · exact (OneEdgeCut.vertex_endpoints (D) hConn v).symm
      constructor
      · intro hv
        exact hvP.resolve_right (fun h => hOut (show w' ∈ Y from h ▸ hv))
      · intro hv
        exact hv.symm ▸ (show w ∈ Y from hIn)
    have hTwo := singleton_components_two Δ f hi hs hd hf β i hSep
    have hg : (D).genus w = 0 := by
      simp only [hY',MulticurveCutData.SideGenus,Finset.sum_singleton,Finset.card_singleton,
        OneEdgeCut.singleton_internal_empty (D) hConn hTwo,Finset.card_empty,Nat.add_zero] at hG
      omega
    obtain ⟨hSide,hGenus,hLabels⟩ := native_singleton_side_pullback Δ f hi hs hd hf β i hSep b
    rw [hg] at hGenus
    exact ⟨U w,hSide,hGenus,hLabels.trans (hY' ▸ hC)⟩

end WP.Geometry.HyperbolicModel.FiniteCut.MarkedCut
