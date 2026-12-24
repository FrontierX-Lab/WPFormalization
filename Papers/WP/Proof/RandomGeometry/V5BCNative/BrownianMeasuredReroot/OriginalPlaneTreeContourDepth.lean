import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeFirstVisitTime

/-! Address lengths are the exact prefix heights of the original
ordered traversal, including its return to the root. -/

set_option autoImplicit false

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation

open DyckStep

private def AddressDepthStep (e : PlaneContourVisit) : Prop :=
  match e.step with
  | U => e.target.length = e.source.length + 1
  | D => e.source.length = e.target.length + 1

private theorem addressDepthStep_map {f : PlaneAddress → PlaneAddress} {offset : ℕ}
    (hf : ∀ a, (f a).length = a.length + offset) {e : PlaneContourVisit} (he : AddressDepthStep e) :
    AddressDepthStep (e.mapAddress f) := by
  unfold AddressDepthStep at he ⊢
  change (match e.step with
    | U => (f e.target).length = (f e.source).length + 1
    | D => (f e.source).length = (f e.target).length + 1)
  cases h : e.step <;> simp only [h, hf] at he ⊢ <;> omega

private theorem planeContour_addressDepthStep (f : PlaneForest) (e : PlaneContourVisit)
    (he : e ∈ planeContour f) : AddressDepthStep e := by
  induction f generalizing e with
  | nil => simp [planeContour] at he
  | node _ l r ihl ihr =>
    simp only [planeContour,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,List.mem_map] at he
    rcases he with ((rfl | ⟨v,hv,rfl⟩) | rfl) | ⟨v,hv,rfl⟩
    · rfl
    · exact addressDepthStep_map (offset := 1) (fun _ => rfl) (ihl _ hv)
    · rfl
    · refine addressDepthStep_map (offset := 0) (fun a => ?_) (ihr _ hv)
      cases a <;> rfl

private def prefixDepthInt (l : List PlaneContourVisit) (i : ℕ) : ℤ :=
  (((l.take i).map PlaneContourVisit.step).count U : ℤ) -
    ((l.take i).map PlaneContourVisit.step).count D

private def addressAt (l : List PlaneContourVisit) (last : PlaneAddress) (i : ℕ) : PlaneAddress :=
  if h : i < l.length then l[i].source else last

private theorem addressAt_cons_succ (e : PlaneContourVisit) (l : List PlaneContourVisit)
    (b : PlaneAddress) (i : ℕ) : addressAt (e :: l) b (i+1) = addressAt l b i := by
  simp only [addressAt,List.length_cons,Nat.succ_lt_succ_iff,List.getElem_cons_succ]

private theorem contourFromTo_next_address (l : List PlaneContourVisit) (a b : PlaneAddress)
    (h : PlaneContourFromTo l a b) (i : ℕ) (hi : i < l.length) :
    addressAt l b (i+1) = l[i].target := by
  induction l generalizing a i with
  | nil => simp at hi
  | cons e tail ih =>
    rw [addressAt_cons_succ]
    cases i with
    | zero =>
      change addressAt tail b 0 = e.target
      cases tail with
      | nil => simpa only [addressAt,List.length_nil,Nat.not_lt_zero,dite_false] using h.2.symm
      | cons e' tail => exact h.2.1.symm
    | succ i => exact ih e.target h.2 i (Nat.lt_of_succ_lt_succ hi)

private theorem contourFromTo_prefixDepth (l : List PlaneContourVisit) (a b : PlaneAddress)
    (hTrack : PlaneContourFromTo l a b) (hSteps : ∀ e ∈ l, AddressDepthStep e) (i : ℕ) :
    prefixDepthInt l i = ((addressAt l b i).length : ℤ) - a.length := by
  induction l generalizing a i with
  | nil =>
    change a = b at hTrack
    subst b
    simp [prefixDepthInt,addressAt]
  | cons e l ih =>
    have ha : a = e.source := hTrack.1
    have hStep := hSteps e List.mem_cons_self
    cases i with
    | zero => simp [prefixDepthInt,addressAt,ha]
    | succ i =>
      have hTail := ih e.target hTrack.2 (fun x hx => hSteps x (List.mem_cons_of_mem _ hx)) i
      rw [addressAt_cons_succ,ha]
      unfold prefixDepthInt at hTail ⊢
      simp only [List.take_succ_cons,List.map_cons,List.count_cons]
      unfold AddressDepthStep at hStep
      cases h : e.step <;> simp [h] at hStep hTail ⊢ <;> omega

/-- The initial vertex of a real plane contour visit has the height
given by the same Dyck word used to encode the original tree. -/
theorem planeContour_source_length_eq_prefixHeight (f : PlaneForest)
    (i : Fin (planeContour f).length) :
    ((planeContour f).get i).source.length = planeDyckPrefixHeight (DyckWord.ofTree f) i.val := by
  let l := planeContour f
  let w := DyckWord.ofTree f
  have hDepth := contourFromTo_prefixDepth l [] [] (planeContour_from_root_to_root f)
    (planeContour_addressDepthStep f) i.val
  have hCount := w.count_D_le_count_U i.val
  have hWord : l.map PlaneContourVisit.step = w.toList := planeContour_steps f
  unfold prefixDepthInt addressAt at hDepth
  rw [dite_eq_left i.isLt,List.map_take,hWord] at hDepth
  simp only [List.length_nil,Nat.cast_zero,sub_zero] at hDepth
  apply Int.ofNat.inj
  change ((l.get i).source.length : ℤ) =
    (((w.toList.take i.val).count U - (w.toList.take i.val).count D : ℕ) : ℤ)
  rw [Nat.cast_sub hCount]
  exact hDepth.symm

/-- The terminal vertex of a real plane contour visit has the next
prefix height, even for the final return to the root. -/
theorem planeContour_target_length_eq_next_prefixHeight (f : PlaneForest)
    (i : Fin (planeContour f).length) :
    ((planeContour f).get i).target.length = planeDyckPrefixHeight (DyckWord.ofTree f) (i.val+1) := by
  let l := planeContour f
  let w := DyckWord.ofTree f
  have hTrack := planeContour_from_root_to_root f
  have hDepth := contourFromTo_prefixDepth l [] [] hTrack
    (planeContour_addressDepthStep f) (i.val+1)
  have hCount := w.count_D_le_count_U (i.val+1)
  have hWord : l.map PlaneContourVisit.step = w.toList := planeContour_steps f
  rw [contourFromTo_next_address l [] [] hTrack i.val i.isLt] at hDepth
  unfold prefixDepthInt at hDepth
  rw [List.map_take,hWord] at hDepth
  simp only [List.length_nil,Nat.cast_zero,sub_zero] at hDepth
  apply Int.ofNat.inj
  change ((l.get i).target.length : ℤ) =
    (((w.toList.take (i.val+1)).count U - (w.toList.take (i.val+1)).count D : ℕ) : ℤ)
  rw [Nat.cast_sub hCount]
  exact hDepth.symm

/-- Up and down visits change the original prefix height by the
corresponding single unit. -/
theorem planeContour_prefixHeight_step (f : PlaneForest) (i : Fin (planeContour f).length) :
    let h := planeDyckPrefixHeight (DyckWord.ofTree f)
    if ((planeContour f).get i).step = U then h (i.val+1) = h i.val + 1
    else h (i.val+1) + 1 = h i.val := by
  dsimp only
  rw [← planeContour_source_length_eq_prefixHeight f i,
    ← planeContour_target_length_eq_next_prefixHeight f i]
  have h := planeContour_addressDepthStep f ((planeContour f).get i) (List.get_mem _ i)
  unfold AddressDepthStep at h
  by_cases hUp : ((planeContour f).get i).step = U
  · rw [ite_eq_left hUp]
    rwa [hUp] at h
  · rw [ite_eq_right hUp]
    have hDown := (DyckStep.dichotomy ((planeContour f).get i).step).resolve_left hUp
    rw [hDown] at h
    exact h.symm

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation
