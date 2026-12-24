import Papers.WP.Proof.RandomGeometry.V5BCNative.PhysicalContourVisitOrder
import Papers.WP.Proof.RandomGeometry.V5BCNative.CodeCoordinates.Atlas

/-! The original visit time of a leaf occurs at the beginning of the
return traversal of its incoming edge. This readout only uses the shape
coordinates of the same strict finite tree. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory
open scoped unitInterval

namespace WP.V5.Brownian.BC

open Common WP.V5.Brownian.BC.Geometry CodeCoordinates HeadBlob

private theorem finite_contour_edge_visits_same_shape (s : Shape) (x y : Coordinates s) :
    contourEdgeVisits (decode s x) = contourEdgeVisits (decode s y) := by
  induction s with
  | nil => rfl
  | node u l r ihl ihr =>
    cases u
    simp only [decode,contourEdgeVisits]
    rw [ihl (leftCoordinates l r x) (leftCoordinates l r y),
      ihr (rightCoordinates l r x) (rightCoordinates l r y)]

private theorem measurable_finite_contour_readout {E : Type*} [MeasurableSpace E]
    (f : List (List Bool × Bool) → E) :
    Measurable (fun t : FiniteTree => f (finiteContourEdgeVisits t)) := by
  apply WP.V5.BC.measurable_sigma_sections
  intro s
  have he (x : Coordinates s) : finiteContourEdgeVisits ⟨s,x⟩ = finiteContourEdgeVisits ⟨s,0⟩ :=
    finite_contour_edge_visits_same_shape s x 0
  change Measurable (fun x : Coordinates s => f (finiteContourEdgeVisits ⟨s,x⟩))
  simp only [he]
  exact measurable_const

private theorem contour_visit_list_head (t : FiniteTree) :
    (finiteContourEdgeVisits t)[0]? = some ([],true) := by
  unfold finiteContourEdgeVisits
  cases decode t.1 t.2 <;> rfl

private theorem contour_visit_list_length_pos (t : FiniteTree) :
    0 < (finiteContourEdgeVisits t).length := by
  apply List.getElem?_eq_some_iff.mp (contour_visit_list_head t) |>.choose

private def returnVisitIndex (e : List (List Bool × Bool)) (p : List Bool) : ℕ :=
  e.findIdx (fun q => q == (p,false))

private theorem return_visit_index_get (t : FiniteTree) (p : List Bool)
    (hp : ValidAddress (.inl t) p) :
    (finiteContourEdgeVisits t)[returnVisitIndex (finiteContourEdgeVisits t) p]? = some (p,false) := by
  let E := finiteContourEdgeVisits t
  have hm : (p,false) ∈ E := by
    apply List.mem_of_mem_filter
    rw [show E = finiteContourEdgeVisits t from rfl, finiteContourEdgeVisits_filter_actual_edge,ite_eq_left hp]
    simp
  have hex : ∃ q ∈ E, q == (p,false) := ⟨(p,false),hm,by simp⟩
  rw [returnVisitIndex,List.findIdx_getElem?_eq_getElem_of_exists hex]
  congr 1
  exact beq_iff_eq.mp (List.findIdx_getElem (w := List.findIdx_lt_length_of_exists hex))

/-- The occurrence of each genuine leaf in the original normalized
contour. The implicit root leaf uses the endpoint zero. -/
def finiteContourLeafVisitTime (t : FiniteTree) (a : Option (List Bool)) : I :=
  match a with
  | none => 0
  | some p =>
    let E := finiteContourEdgeVisits t
    let k := returnVisitIndex E p
    ⟨(k : ℝ) / E.length, div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), by
      apply (div_le_iff₀ (Nat.cast_pos.mpr (contour_visit_list_length_pos t))).mpr
      rw [one_mul]
      have hk : k ≤ E.length := List.findIdx_le_length
      exact_mod_cast hk⟩

/-- The normalized time of an original non-root leaf is the time
at its actual returning visit index. -/
theorem finiteContourLeafVisitTime_at_return_visit (t : FiniteTree) (p : List Bool)
    (hp : ValidAddress (.inl t) p) :
    ∃ i : Fin (finiteContourEdgeVisits t).length,
      (finiteContourEdgeVisits t).get i = (p,false) ∧
        (finiteContourLeafVisitTime t (some p):ℝ) =
          (i.val:ℝ)/(finiteContourEdgeVisits t).length := by
  obtain ⟨hi,he⟩ := List.getElem?_eq_some_iff.mp (return_visit_index_get t p hp)
  exact ⟨⟨_,hi⟩,he,rfl⟩

theorem measurable_finiteContourLeafVisitTime :
    Measurable (fun q : StrictFiniteTree 0 × Option (List Bool) =>
      finiteContourLeafVisitTime q.1.val q.2) := by
  apply measurable_prod_option
  · exact measurable_const
  · apply measurable_from_prod_countable_left
    intro p
    let f (E : List (List Bool × Bool)) : ℝ := (returnVisitIndex E p : ℝ) / E.length
    exact ((measurable_finite_contour_readout f).comp measurable_subtype_coe).subtype_mk

/-- The return occurrence of each true leaf address distinguishes its
normalized time from every other address, including the root endpoint. -/
theorem finiteContourLeafVisitTime_injective (t : FiniteTree) :
    Function.Injective (fun v : Vertex (.inl t) => finiteContourLeafVisitTime t v.val) := by
  intro v w h
  rcases v with ⟨v,hv⟩
  rcases w with ⟨w,hw⟩
  let E := finiteContourEdgeVisits t
  have hLen : (E.length : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (contour_visit_list_length_pos t).ne'
  have hK (p : List Bool) (hp : ValidAddress (.inl t) p) :
      returnVisitIndex E p ≠ 0 := by
    intro he
    have hh := return_visit_index_get t p hp
    change E[returnVisitIndex E p]? = some (p,false) at hh
    rw [he,contour_visit_list_head t] at hh
    exact Bool.noConfusion (congrArg Prod.snd (Option.some.inj hh))
  apply Subtype.ext
  cases v with
  | none =>
    cases w with
    | none => rfl
    | some q =>
      have hq := congrArg Subtype.val h
      change (0:ℝ) = (returnVisitIndex E q : ℝ) / E.length at hq
      have hz := (div_eq_zero_iff.mp hq.symm).resolve_right hLen
      exact (hK q hw (Nat.cast_eq_zero.mp hz)).elim
  | some p =>
    cases w with
    | none =>
      have hp := congrArg Subtype.val h
      change (returnVisitIndex E p : ℝ) / E.length = 0 at hp
      have hz := (div_eq_zero_iff.mp hp).resolve_right hLen
      exact (hK p hv (Nat.cast_eq_zero.mp hz)).elim
    | some q =>
      have hPQ := congrArg Subtype.val h
      change (returnVisitIndex E p : ℝ) / E.length = (returnVisitIndex E q : ℝ) / E.length at hPQ
      have hk : returnVisitIndex E p = returnVisitIndex E q := by
        exact_mod_cast (div_left_inj' hLen).mp hPQ
      have hp := return_visit_index_get t p hv
      have hq := return_visit_index_get t q hw
      change E[returnVisitIndex E p]? = some (p,false) at hp
      change E[returnVisitIndex E q]? = some (q,false) at hq
      rw [hk,hq] at hp
      exact congrArg (some ∘ Prod.fst) (Option.some.inj hp).symm

private def leafPaths {α : Type*} : BinaryTree α → List (List Bool)
  | .nil => [[]]
  | .node _ l r => (leafPaths l).map (false :: ·) ++ (leafPaths r).map (true :: ·)

private theorem leafPaths_length {α : Type*} (t : BinaryTree α) :
    (leafPaths t).length = t.numLeaves := by
  induction t with
  | nil => rfl
  | node a l r hl hr => simp [leafPaths,BinaryTree.numLeaves,hl,hr]

private theorem mem_leafPaths_iff_finite_trace (c : Code) (T : AngleTree) (L : ℝ) (p : List Bool) :
    p ∈ leafPaths T ↔ ∃ L', traceFrom c (.finite T,L) p = some (.finite .nil,L') := by
  induction p generalizing T L with
  | nil =>
    cases T <;> simp [leafPaths,traceFrom]
  | cons b p ih =>
    cases T with
    | nil =>
      simp only [leafPaths,List.mem_singleton,reduceCtorEq,false_iff]
      simp only [traceFrom,List.foldl_cons,nextState,Option.bind_some,Option.map_none]
      rw [List.foldl_fixed' (fun _ => rfl)]
      simp
    | node ab l r =>
      cases b
      · have h := ih l (L+leftLabelIncrement ab.1 ab.2)
        simpa [leafPaths,List.mem_map,traceFrom,List.foldl_cons,nextState] using h
      · have h := ih r (L+rightLabelIncrement ab.1 ab.2)
        simpa [leafPaths,List.mem_map,traceFrom,List.foldl_cons,nextState] using h

private theorem leafPaths_decode (s : Shape) (x : Coordinates s) :
    leafPaths (decode s x) = leafPaths s := by
  induction s with
  | nil => rfl
  | node u l r hl hr =>
    cases u
    simp only [decode,leafPaths]
    rw [hl (leftCoordinates l r x), hr (rightCoordinates l r x)]

/-- All genuine leaf addresses in their physical plane order. The
implicit root has the first label. These labels use only the original
shape and cover precisely the leaves of the actual gluing. -/
def finitePhysicalLeafAddresses (t : FiniteTree) : List (Option (List Bool)) :=
  none :: (leafPaths t.1).map some

theorem finitePhysicalLeafAddresses_length (t : FiniteTree) :
    (finitePhysicalLeafAddresses t).length = t.1.numLeaves+1 := by
  simp [finitePhysicalLeafAddresses,leafPaths_length]

theorem finitePhysicalLeafAddresses_mem_iff (t : FiniteTree) (a : Option (List Bool)) :
    a ∈ finitePhysicalLeafAddresses t ↔
      ∃ v : Vertex (.inl t), IsLeaf (.inl t) v ∧ v.val = a := by
  cases a with
  | none =>
    exact ⟨fun _ => ⟨rootVertex (.inl t),rfl,rfl⟩,fun _ => by simp [finitePhysicalLeafAddresses]⟩
  | some p =>
    let c : Code := .inl t
    have h : p ∈ leafPaths t.1 ↔ ∃ L, trace c p = some (.finite .nil,L) := by
      rw [← leafPaths_decode t.1 t.2]
      exact mem_leafPaths_iff_finite_trace c (decode t.1 t.2) 0 p
    constructor
    · intro hp
      have hp' : p ∈ leafPaths t.1 := by simpa [finitePhysicalLeafAddresses] using hp
      obtain ⟨L,hL⟩ := h.mp hp'
      have hValid : ValidAddress c p := by simp [ValidAddress,hL]
      refine ⟨addressVertex c p hValid,?_,rfl⟩
      change (trace c p).bind (fun q => nodeAngles c q.1) = none
      simp [hL,nodeAngles]
    · rintro ⟨⟨q,hq⟩,hleaf,hp⟩
      change q = some p at hp
      subst q
      change ValidAddress c p at hq
      obtain ⟨⟨s,L⟩,hTrace⟩ := Option.isSome_iff_exists.mp hq
      change (trace c p).bind (fun q => nodeAngles c q.1) = none at hleaf
      rw [hTrace,Option.bind_some] at hleaf
      have hFinite : ∃ T, s = TraceState.finite T := by
        have hAll : ∀ (T : AngleTree) (b : ℝ) (w : List Bool) (s' : TraceState) (d : ℝ),
            traceFrom c (.finite T,b) w = some (s',d) → ∃ U, s' = TraceState.finite U := by
          intro T b w
          induction w generalizing T b with
          | nil =>
            intro s' d he
            exact ⟨T,(congrArg Prod.fst (Option.some.inj he)).symm⟩
          | cons k w ih =>
            intro s' d he
            cases T with
            | nil =>
              simp only [traceFrom,List.foldl_cons,nextState,Option.bind_some,Option.map_none] at he
              rw [List.foldl_fixed' (fun _ => rfl)] at he
              cases he
            | node ab l r =>
              cases k
              · apply ih l (b + leftLabelIncrement ab.1 ab.2) s' d
                simpa [traceFrom,List.foldl_cons,nextState] using he
              · apply ih r (b + rightLabelIncrement ab.1 ab.2) s' d
                simpa [traceFrom,List.foldl_cons,nextState] using he
        exact hAll (decode t.1 t.2) 0 p s L hTrace
      obtain ⟨U,rfl⟩ := hFinite
      cases U with
      | nil =>
        have hm := h.mpr ⟨L,hTrace⟩
        simpa [finitePhysicalLeafAddresses] using hm
      | node a l r => simp [nodeAngles] at hleaf

private theorem leafPaths_nodup {α : Type*} (t : BinaryTree α) : (leafPaths t).Nodup := by
  induction t with
  | nil => simp [leafPaths]
  | node a l r hl hr =>
    rw [leafPaths,List.nodup_append]
    refine ⟨hl.map (fun _ _ h => List.cons.inj h |>.2),
      hr.map (fun _ _ h => List.cons.inj h |>.2),?_⟩
    intro a ha b hb
    obtain ⟨a',_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨b',_,rfl⟩ := List.mem_map.mp hb
    simp

theorem finitePhysicalLeafAddresses_nodup (t : FiniteTree) :
    (finitePhysicalLeafAddresses t).Nodup := by
  rw [finitePhysicalLeafAddresses,List.nodup_cons]
  exact ⟨by simp,(leafPaths_nodup t.1).map (Option.some_injective (List Bool))⟩

/-- Use the explicit finite list rather than a choice of measurable
geometric atlas labels. Sections of the address map are constant on
each original shape cell. The root is the fallback for a size mismatch. -/
def finitePhysicalLeafAddressAt (t : StrictFiniteTree 0) (i : ℕ) : Option (List Bool) :=
  ((finitePhysicalLeafAddresses t.val)[i]?).getD none

theorem measurable_finitePhysicalLeafAddressAt (i : ℕ) :
    Measurable (fun t : StrictFiniteTree 0 => finitePhysicalLeafAddressAt t i) := by
  have h : Measurable (fun t : FiniteTree => ((finitePhysicalLeafAddresses t)[i]?).getD none) := by
    apply WP.V5.BC.measurable_sigma_sections
    intro s
    change Measurable (fun _ : Coordinates s => ((none :: (leafPaths s).map some)[i]?).getD none)
    exact measurable_const
  exact h.comp measurable_subtype_coe

theorem finitePhysicalLeafAddressAt_leaf (t : StrictFiniteTree 0) (i : ℕ) :
    ∃ v : Vertex (.inl t.val), IsLeaf (.inl t.val) v ∧ v.val = finitePhysicalLeafAddressAt t i := by
  apply (finitePhysicalLeafAddresses_mem_iff _ _).mp
  rcases h : (finitePhysicalLeafAddresses t.val)[i]? with _ | a
  · rw [finitePhysicalLeafAddressAt,h,Option.getD_none]
    simp [finitePhysicalLeafAddresses]
  · simpa only [finitePhysicalLeafAddressAt,h,Option.getD_some] using List.mem_of_getElem? h

theorem finitePhysicalLeafAddressAt_surj (t : StrictFiniteTree 0)
    (v : Vertex (.inl t.val)) (hv : IsLeaf (.inl t.val) v) :
    ∃ i : Fin (t.val.1.numLeaves+1), finitePhysicalLeafAddressAt t i = v.val := by
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp ((finitePhysicalLeafAddresses_mem_iff _ _).mpr ⟨v,hv,rfl⟩)
  have hI : i < t.val.1.numLeaves+1 := by simpa only [finitePhysicalLeafAddresses_length] using hi
  exact ⟨⟨i,hI⟩,by simp [finitePhysicalLeafAddressAt,List.getElem?_eq_getElem hi,he]⟩

theorem finitePhysicalLeafAddressAt_injective (t : StrictFiniteTree 0) :
    Function.Injective (fun i : Fin (t.val.1.numLeaves+1) => finitePhysicalLeafAddressAt t i) := by
  intro i j h
  have hi : i.val < (finitePhysicalLeafAddresses t.val).length := by rw [finitePhysicalLeafAddresses_length]; exact i.isLt
  have hj : j.val < (finitePhysicalLeafAddresses t.val).length := by rw [finitePhysicalLeafAddresses_length]; exact j.isLt
  have hGet : (finitePhysicalLeafAddresses t.val)[i.val] = (finitePhysicalLeafAddresses t.val)[j.val] := by
    simpa only [finitePhysicalLeafAddressAt,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj,
      Option.getD_some] using h
  exact Fin.ext ((finitePhysicalLeafAddresses_nodup t.val).eq_of_getElem_eq hi hj hGet)

private theorem leaf_return_visit_bounds (T : AngleTree) (i : ℕ) (p : List Bool)
    (hp : (leafPaths T)[i]? = some p) :
    ∃ k : ℕ, (contourEdgeVisits T)[k]? = some (p,false) ∧
      k ≤ 4*i+1+p.length ∧ 4*i+1 ≤ k+p.length := by
  induction T generalizing i p with
  | nil =>
      have hI : i = 0 := by
        have := (List.getElem?_eq_some_iff.mp hp).1
        simpa [leafPaths] using this
      subst i
      have hp' : p = [] := by simpa [leafPaths] using hp.symm
      subst p
      exact ⟨1,rfl,by decide,by decide⟩
  | node ab L R ihL ihR =>
      let A := (contourEdgeVisits L).map (fun q => (false :: q.1,q.2))
      let B := (contourEdgeVisits R).map (fun q => (true :: q.1,q.2))
      let PL := (leafPaths L).map (false :: ·)
      let PR := (leafPaths R).map (true :: ·)
      have hLA : A.length = (contourEdgeVisits L).length := List.length_map _
      have hLB : B.length = (contourEdgeVisits R).length := List.length_map _
      have hPL : PL.length = (leafPaths L).length := List.length_map _
      change (PL ++ PR)[i]? = some p at hp
      by_cases hL : i < PL.length
      · rw [List.getElem?_append_left hL] at hp
        change ((leafPaths L).map (false :: ·))[i]? = _ at hp
        rw [List.getElem?_map] at hp
        obtain ⟨q,hq,rfl⟩ := Option.map_eq_some_iff.mp hp
        obtain ⟨k,hGet,h₁,h₂⟩ := ihL i q hq
        have hK : k < A.length := hLA.symm ▸ (List.getElem?_eq_some_iff.mp hGet).1
        refine ⟨k+1,?_,by simp only [List.length_cons]; omega,by simp only [List.length_cons]; omega⟩
        change (([],true) :: (A ++ B ++ [([],false)]))[k+1]? = _
        rw [List.getElem?_cons_succ,List.append_assoc A B,List.getElem?_append_left hK]
        simp only [A,List.getElem?_map,hGet,Option.map_some]
      · rw [List.getElem?_append_right (le_of_not_gt hL)] at hp
        let r := i-PL.length
        change ((leafPaths R).map (true :: ·))[r]? = _ at hp
        rw [List.getElem?_map] at hp
        obtain ⟨q,hq,rfl⟩ := Option.map_eq_some_iff.mp hp
        obtain ⟨k,hGet,h₁,h₂⟩ := ihR r q hq
        have hK : k < B.length := hLB.symm ▸ (List.getElem?_eq_some_iff.mp hGet).1
        have hLen : A.length + 2 = 4*PL.length := by
          rw [hLA,hPL,leafPaths_length]
          exact contourEdgeVisits_length_add_two L
        have hEq : r+PL.length = i := Nat.sub_add_cancel (le_of_not_gt hL)
        refine ⟨A.length+k+1,?_,by simp only [List.length_cons]; omega,by simp only [List.length_cons]; omega⟩
        change (([],true) :: (A ++ B ++ [([],false)]))[A.length+k+1]? = _
        rw [List.getElem?_cons_succ,List.append_assoc A B,List.getElem?_append_right (Nat.le_add_right _ _)]
        rw [show A.length+k-A.length = k by omega,List.getElem?_append_left hK]
        simp only [B,List.getElem?_map,hGet,Option.map_some]

private theorem finite_leaf_paths_decode (s : Shape) (x : Coordinates s) :
    leafPaths (decode s x) = leafPaths s := by
  induction s with
  | nil => rfl
  | node u l r ihl ihr =>
      cases u
      simp only [decode,leafPaths]
      rw [ihl (leftCoordinates l r x),ihr (rightCoordinates l r x)]

/-- The original left-first finite leaf rank reads its actual return
visit, up to the route depth and the three fixed incoming steps. -/
theorem finitePhysicalLeafAddressAt_contour_return_bounds (t : StrictFiniteTree 0)
    (i : Fin (t.val.1.numLeaves+1)) (hi : 0 < i.val) :
    ∃ (p : List Bool) (k : ℕ), finitePhysicalLeafAddressAt t i = some p ∧
      (finiteContourEdgeVisits t.val)[k]? = some (p,false) ∧
      k ≤ 4*i.val+p.length+3 ∧ 4*i.val ≤ k+p.length+3 := by
  let r := i.val-1
  have hI : r+1 = i.val := Nat.sub_add_cancel (Nat.succ_le_of_lt hi)
  have hr : r < (leafPaths t.val.1).length := by
    rw [leafPaths_length]
    have hh := i.isLt
    omega
  let p := (leafPaths t.val.1)[r]
  have hp : (leafPaths t.val.1)[r]? = some p := List.getElem?_eq_getElem hr
  have hAddr : finitePhysicalLeafAddressAt t i = some p := by
    unfold finitePhysicalLeafAddressAt finitePhysicalLeafAddresses
    rw [←hI,List.getElem?_cons_succ,List.getElem?_map,hp]
    rfl
  have hDecode : (leafPaths (decode t.val.1 t.val.2))[r]? = some p := by
    rw [finite_leaf_paths_decode]
    exact hp
  obtain ⟨k,hK,h₁,h₂⟩ := leaf_return_visit_bounds (decode t.val.1 t.val.2) r p hDecode
  exact ⟨p,k,hAddr,hK,by omega,by omega⟩

end WP.V5.Brownian.BC
